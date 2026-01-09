package io.github.twalgor.safesep;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.XBitSet;

import java.util.HashMap;
import java.util.Map;

public class RootedMinorBoundedDepthBacktrack extends RootedMinor {
    private static final int N_MAX = 20;
    public Minor rMinor;

    public RootedMinorBoundedDepthBacktrack(final Graph g, final XBitSet root) {
        super(g, root);
        assert root.isSubset(g.all);
    }

    private static Minor restrictMinor(final Minor minor, final XBitSet root) {
        final XBitSet[] components = new XBitSet[root.cardinality()];
        int i = 0;
        for (final XBitSet compo : minor.components) {
            if (compo.intersects(root)) {
                components[i++] = compo;
            }
        }
        assert i == root.cardinality();
        return new Minor(minor.g, components);
    }

    private static int minDeg(final Graph h, final XBitSet vs) {
        int min = -1;
        for (int v = vs.nextSetBit(0); v >= 0; v = vs.nextSetBit(v + 1)) {
            final int deg = h.neighborSet[v].cardinality();
            if (min == -1 || deg < min) {
                min = deg;
            }
        }
        return min;
    }

    private static int bestVertex(final Map<Integer, XBitSet[]> map) {
        assert !map.isEmpty();
        int best = -1;
        int tBest = 0;
        for (final Map.Entry<Integer, XBitSet[]> entry : map.entrySet()) {
            final int v = entry.getKey();
            final XBitSet[] val = map.get(v);
//      System.out.println(v + " " + val[0] + " " + val[1]);
            final XBitSet target = val[0].intersectWith(val[1]);
            if (target.isEmpty()) {
                continue;
            }
            if (best == -1 ||
                    target.cardinality() < tBest) {
                best = v;
                tBest = target.cardinality();
            }
        }
        return best;
    }

    private static int deff(final Graph h) {
        return h.n * (h.n - 1) / 2 - h.numberOfEdges();
    }

    public boolean hasCliqueMinor() {
        for (final int v : root.toArray()) {
            if (g.isClique(root.removeBit(v))) {
                final XBitSet[] compos = new XBitSet[root.cardinality()];
                int i = 0;
                for (final int w : root.toArray()) {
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
        final Map<Integer, XBitSet[]> map = initialMap();
        final Minor minor = new Minor(g);
        searchBestMinor(0, minor, map);

        final Graph h = rMinor.getGraph();
        return h.numberOfEdges() == h.n * (h.n - 1) / 2;
    }

    private void searchBestMinor(final int d, Minor minor, final Map<Integer, XBitSet[]> map) {
//    System.out.println(d + " " + minor.m + " " + map.size());
        if (map.isEmpty()) {
            if (rMinor == null ||
                    deff(minor.getGraph()) < deff(rMinor.getGraph())) {
                rMinor = minor;
            }
            return;
        }
        if (d >= N_MAX) {
            while (minor.m > root.cardinality()) {
                final Minor minor1 = bestGreedyContraction(minor);
                if (minor1 == null) {
                    minor = restrictMinor(minor, root);
                } else {
                    minor = minor1;
                }
            }
            if (rMinor == null ||
                    deff(minor.getGraph()) < deff(rMinor.getGraph())) {
                rMinor = minor;
            }
            return;
        }

        final int v = bestVertex(map);
        if (v == -1) {
            return;
        }
        final XBitSet[] val = map.get(v);
        final XBitSet nb = val[0].intersectWith(val[1]);
        for (int r = nb.nextSetBit(0); r >= 0; r = nb.nextSetBit(r + 1)) {
            final Minor minor1 = minor.contract(minor.map[r], minor.map[v]);
            final Map<Integer, XBitSet[]> map1 = updateNeighbors(r, v, map);
            searchBestMinor(d + 1, minor1, map1);
            if (rMinor != null &&
                    deff(rMinor.getGraph()) == 0) {
                return;
            }
        }

        if (!val[1].isSubset(nb)) {
            final Map<Integer, XBitSet[]> map1 = new HashMap<>();
            for (final Map.Entry<Integer, XBitSet[]> entry : map.entrySet()) {
                final int w = entry.getKey();
                if (w != v) {
                    map1.put(w, map.get(w));
                }
            }
            map1.put(v, new XBitSet[]{val[0], val[1].subtract(nb)});
            searchBestMinor(d, minor, map1);
        }
    }

    private Minor bestGreedyContraction(final Minor minor) {
        final Graph h = minor.getGraph();
        final XBitSet root1 = root.convert(minor.map);
        Minor best = null;
        int maxMinBest = 0;
        for (int v = root1.nextSetBit(0); v >= 0; v = root1.nextSetBit(v + 1)) {
            final XBitSet nb = h.neighborSet[v].subtract(root1);
            for (int w = nb.nextSetBit(0); w >= 0; w = nb.nextSetBit(w + 1)) {
                final Minor minor1 = minor.contract(v, w);
                final int mm = minDeg(minor1.getGraph(), root.convert(minor1.map));
                if (best == null || mm > maxMinBest) {
                    best = minor1;
                    maxMinBest = mm;
                }
            }
        }
        assert best != null;
        return best;
    }

    private Map<Integer, XBitSet[]> updateNeighbors(final int r, final int v, final Map<Integer, XBitSet[]> map) {
        final Map<Integer, XBitSet[]> map1 = new HashMap<>();
        for (final Map.Entry<Integer, XBitSet[]> entry : map.entrySet()) {
            final int w = entry.getKey();
            if (w == v) {
                continue;
            }
            final XBitSet[] val = map.get(w);
            if (!val[0].get(r) && g.neighborSet[v].get(w)) {
                map1.put(w, new XBitSet[]{val[0].addBit(r), val[1]});
            } else {
                map1.put(w, val);
            }
        }
        return map1;
    }

    private Map<Integer, XBitSet[]> initialMap() {
        final Map<Integer, XBitSet[]> map = new HashMap<>();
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
