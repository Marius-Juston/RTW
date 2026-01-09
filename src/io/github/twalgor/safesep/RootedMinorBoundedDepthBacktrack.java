package io.github.twalgor.safesep;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.XBitSet;

import java.util.HashMap;
import java.util.Map;

public class RootedMinorBoundedDepthBacktrack extends RootedMinor {
    private static final int N_MAX = 20;
    public Minor rMinor;

    public RootedMinorBoundedDepthBacktrack(Graph g, XBitSet root) {
        super(g, root);
    }

    private static Minor restrictMinor(Minor minor, XBitSet root) {
        XBitSet[] components = new XBitSet[root.cardinality()];
        int i = 0;
        for (XBitSet compo : minor.components) {
            if (compo.intersects(root)) {
                components[i] = compo;
                i++;
            }
        }
        return new Minor(minor.g, components);
    }

    private static int minDeg(Graph h, XBitSet vs) {
        int min = -1;
        for (int v = vs.nextSetBit(0); 0 <= v; v = vs.nextSetBit(v + 1)) {
            int deg = h.neighborSet[v].cardinality();
            if (-1 == min || deg < min) {
                min = deg;
            }
        }
        return min;
    }

    private static int bestVertex(Map<Integer, XBitSet[]> map) {
        int best = -1;
        int tBest = 0;
        for (Map.Entry<Integer, XBitSet[]> entry : map.entrySet()) {
            int v = entry.getKey();
            XBitSet[] val = map.get(v);
//      System.out.println(v + " " + val[0] + " " + val[1]);
            XBitSet target = val[0].intersectWith(val[1]);
            if (target.isEmpty()) {
                continue;
            }
            if (-1 == best ||
                    target.cardinality() < tBest) {
                best = v;
                tBest = target.cardinality();
            }
        }
        return best;
    }

    private static int deff(Graph h) {
        return h.n * (h.n - 1) / 2 - h.numberOfEdges();
    }

    public boolean hasCliqueMinor() {
        for (int v : root.toArray()) {
            if (g.isClique(root.removeBit(v))) {
                XBitSet[] compos = new XBitSet[root.cardinality()];
                int i = 0;
                for (int w : root.toArray()) {
                    if (w == v) {
                        compos[i] = g.all.subtract(root).addBit(v);
                    } else {
                        compos[i] = new XBitSet(new int[]{w});
                    }
                    i++;
                }
                rMinor = new Minor(g, compos);
                return true;
            }
        }
        Map<Integer, XBitSet[]> map = initialMap();
        Minor minor = new Minor(g);
        searchBestMinor(0, minor, map);

        Graph h = rMinor.getGraph();
        return h.numberOfEdges() == h.n * (h.n - 1) / 2;
    }

    private void searchBestMinor(int d, Minor minor, Map<Integer, XBitSet[]> map) {
//    System.out.println(d + " " + minor.m + " " + map.size());
        if (map.isEmpty()) {
            if (null == this.rMinor ||
                    deff(minor.getGraph()) < deff(rMinor.getGraph())) {
                rMinor = minor;
            }
            return;
        }
        if (N_MAX <= d) {
            while (minor.m > root.cardinality()) {
                Minor minor1 = bestGreedyContraction(minor);
                if (null == minor1) {
                    minor = restrictMinor(minor, root);
                } else {
                    minor = minor1;
                }
            }
            if (null == this.rMinor ||
                    deff(minor.getGraph()) < deff(rMinor.getGraph())) {
                rMinor = minor;
            }
            return;
        }

        int v = bestVertex(map);
        if (-1 == v) {
            return;
        }
        XBitSet[] val = map.get(v);
        XBitSet nb = val[0].intersectWith(val[1]);
        for (int r = nb.nextSetBit(0); 0 <= r; r = nb.nextSetBit(r + 1)) {
            Minor minor1 = minor.contract(minor.map[r], minor.map[v]);
            Map<Integer, XBitSet[]> map1 = updateNeighbors(r, v, map);
            searchBestMinor(d + 1, minor1, map1);
            if (null != this.rMinor &&
                    0 == RootedMinorBoundedDepthBacktrack.deff(this.rMinor.getGraph())) {
                return;
            }
        }

        if (!val[1].isSubset(nb)) {
            Map<Integer, XBitSet[]> map1 = new HashMap<>();
            for (Map.Entry<Integer, XBitSet[]> entry : map.entrySet()) {
                int w = entry.getKey();
                if (w != v) {
                    map1.put(w, map.get(w));
                }
            }
            map1.put(v, new XBitSet[]{val[0], val[1].subtract(nb)});
            searchBestMinor(d, minor, map1);
        }
    }

    private Minor bestGreedyContraction(Minor minor) {
        Graph h = minor.getGraph();
        XBitSet root1 = root.convert(minor.map);
        Minor best = null;
        int maxMinBest = 0;
        for (int v = root1.nextSetBit(0); 0 <= v; v = root1.nextSetBit(v + 1)) {
            XBitSet nb = h.neighborSet[v].subtract(root1);
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                Minor minor1 = minor.contract(v, w);
                int mm = minDeg(minor1.getGraph(), root.convert(minor1.map));
                if (null == best || mm > maxMinBest) {
                    best = minor1;
                    maxMinBest = mm;
                }
            }
        }

        return best;
    }

    private Map<Integer, XBitSet[]> updateNeighbors(int r, int v, Map<Integer, XBitSet[]> map) {
        Map<Integer, XBitSet[]> map1 = new HashMap<>();
        for (Map.Entry<Integer, XBitSet[]> entry : map.entrySet()) {
            int w = entry.getKey();
            if (w == v) {
                continue;
            }
            XBitSet[] val = map.get(w);
            if (!val[0].get(r) && g.neighborSet[v].get(w)) {
                map1.put(w, new XBitSet[]{val[0].addBit(r), val[1]});
            } else {
                map1.put(w, val);
            }
        }
        return map1;
    }

    private Map<Integer, XBitSet[]> initialMap() {
        Map<Integer, XBitSet[]> map = new HashMap<>();
        for (int v = 0; v < g.n; v++) {
            if (root.get(v)) {
                continue;
            }
            map.put(v, new XBitSet[]{
                    g.neighborSet[v].intersectWith(root),
                    root
            });
        }
        return map;
    }

}
