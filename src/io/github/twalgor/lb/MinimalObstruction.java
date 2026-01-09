package io.github.twalgor.lb;

import io.github.twalgor.acsd.ACSDecomposition;
import io.github.twalgor.common.*;
import io.github.twalgor.decomposer.SemiPID;

import java.util.*;

class MinimalObstruction {
    //  static boolean TRACE = true;
    private final Graph g;
    private final int k;

    MinimalObstruction(Graph g, int k) {
        this.g = g;
        this.k = k;

    }

    private static int extraVertex(XBitSet sep, Graph h) {
        for (int v : sep.toArray()) {
            if (h.isClique(sep.removeBit(v))) {
                return v;
            }
        }
        return -1;
    }

    private static boolean isFeasible(Graph h, int k) {
        SemiPID spid = new SemiPID(h, k, false);
        return spid.isFeasible();
    }

    private static int evaluate(Edge e, Graph h) {
        int u = e.u;
        int v = e.v;

        return Math.min(deff(u, v, h), deff(v, u, h));
    }

    private static int deff(int u, int v, Graph h) {
        XBitSet nb = h.neighborSet[u].removeBit(v);
        int missing = 0;
        for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
            XBitSet miss = nb.subtract(h.neighborSet[w]).removeBit(w);
            missing += miss.cardinality();
        }
        return missing / 2;
    }

    private static ArrayList<Edge> inheritAvailable(Iterable<? extends Edge> available, Minor minor, Iterable<? extends Edge> rejected) {
        Graph h = minor.getGraph();
        ArrayList<Edge> inherited = new ArrayList<>();
        for (Edge e : available) {
            int u = minor.map[e.u];
            int v = minor.map[e.v];
            if (u != v) {
                inherited.add(new Edge(u, v, h.n));
            }
        }
        if (null != rejected) {
            Collection<Edge> rejected1 = new HashSet<>();
            for (Edge e : rejected) {
                int u = minor.map[e.u];
                int v = minor.map[e.v];
                rejected1.add(new Edge(u, v, h.n));
            }
            inherited.removeAll(rejected1);
        }
        sortAvailable(inherited, h);
        return inherited;
    }

    private static void sortAvailable(List<? extends Edge> available, Graph h) {
        Map<Edge, Integer> valueMap = new HashMap<>();
        for (Edge e : available) {
            valueMap.put(e, evaluate(e, h));
        }
        available.sort(Comparator.comparingInt(valueMap::get));
    }

    public Minor minimal() {
        List<Edge> available = g.edgeList();
        sortAvailable(available, g);

        Minor minor = new Minor(g);
        Graph h = g;
        boolean moving = true;
        while (moving) {

            if (h.isClique(h.all)) {
                break;
            }
            moving = false;
            ACSDecomposition acsd = new ACSDecomposition(h);
            acsd.decomposeByACS();
            if (1 < acsd.acAtoms.size()) {
                XBitSet[] aa = acsd.acAtoms.toArray(new XBitSet[0]);
                Arrays.sort(aa, (a1, a2) -> -XBitSet.cardinalityComparator.compare(a1, a2));
                LocalGraph lg = null;
                for (XBitSet atom : aa) {
                    LocalGraph lg1 = new LocalGraph(h, atom);
                    if (!isFeasible(lg1.h, k)) {
                        lg = lg1;
                        break;
                    }
                }

                XBitSet[] components = new XBitSet[lg.h.n];
                for (int v = 0; v < components.length; v++) {
                    components[v] = new XBitSet(new int[]{lg.inv[v]});
                }
                Iterable<XBitSet> compos = h.separatedComponents(lg.h.all.convert(lg.inv));
                for (XBitSet compo : compos) {
                    XBitSet sep = h.neighborSet(compo);
                    int w = extraVertex(sep, h);

                    int v = lg.conv[w];
                    components[v].or(compo);
                }
                Minor minor1 = new Minor(h, components);
                minor = minor1.composeWith(minor);
                h = minor.getGraph();
                moving = true;
                available = inheritAvailable(available, minor1, null);
                continue;
            }
            Collection<Edge> rejected = new HashSet<>();
            for (Edge e : available.toArray(new Edge[0])) {
                available.remove(e);
                Minor minor1 = minor.contract(e.u, e.v);
                Graph h1 = minor1.getGraph();
                if (!isFeasible(h1, k)) {
                    Minor iMinor = minor1.rebase(minor);
                    available = inheritAvailable(available, iMinor, rejected);
                    minor = minor1;
                    h = h1;
                    moving = true;
                    break;
                } else {
                    rejected.add(e);
                }
            }
        }
        return minor;
    }

}
