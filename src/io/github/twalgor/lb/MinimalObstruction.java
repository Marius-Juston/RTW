package io.github.twalgor.lb;

import io.github.twalgor.acsd.ACSDecomposition;
import io.github.twalgor.common.*;
import io.github.twalgor.decomposer.SemiPID;

import java.util.*;

class MinimalObstruction {
    //  static boolean TRACE = true;
    private final Graph g;
    private final int k;

    MinimalObstruction(final Graph g, final int k) {
        this.g = g;
        this.k = k;
        assert !isFeasible(g, k); // tw(g) is k + 1 or larger
    }

    private static int extraVertex(final XBitSet sep, final Graph h) {
        for (final int v : sep.toArray()) {
            if (h.isClique(sep.removeBit(v))) {
                return v;
            }
        }
        return -1;
    }

    private static boolean isFeasible(final Graph h, final int k) {
        final SemiPID spid = new SemiPID(h, k, false);
        return spid.isFeasible();
    }

    private static int evaluate(final Edge e, final Graph h) {
        final int u = e.u;
        final int v = e.v;

        return Math.min(deff(u, v, h), deff(v, u, h));
    }

    private static int deff(final int u, final int v, final Graph h) {
        final XBitSet nb = h.neighborSet[u].removeBit(v);
        int missing = 0;
        for (int w = nb.nextSetBit(0); w >= 0; w = nb.nextSetBit(w + 1)) {
            final XBitSet miss = nb.subtract(h.neighborSet[w]).removeBit(w);
            missing += miss.cardinality();
        }
        return missing / 2;
    }

    public Minor minimal() {
        List<Edge> available = g.edgeList();
        sortAvailable(available, g);

        Minor minor = new Minor(g);
        Graph h = g;
        boolean moving = true;
        while (moving) {
            assert !isFeasible(h, k);
            if (h.isClique(h.all)) {
                break;
            }
            moving = false;
            final ACSDecomposition acsd = new ACSDecomposition(h);
            acsd.decomposeByACS();
            if (acsd.acAtoms.size() > 1) {
                final XBitSet[] aa = acsd.acAtoms.toArray(new XBitSet[0]);
                Arrays.sort(aa, (a1, a2) -> -XBitSet.cardinalityComparator.compare(a1, a2));
                LocalGraph lg = null;
                for (final XBitSet atom : aa) {
                    final LocalGraph lg1 = new LocalGraph(h, atom);
                    if (!isFeasible(lg1.h, k)) {
                        lg = lg1;
                        break;
                    }
                }
                assert lg != null;
                final XBitSet[] components = new XBitSet[lg.h.n];
                for (int v = 0; v < components.length; v++) {
                    components[v] = new XBitSet(new int[]{lg.inv[v]});
                }
                final Iterable<XBitSet> compos = h.separatedComponents(lg.h.all.convert(lg.inv));
                for (final XBitSet compo : compos) {
                    final XBitSet sep = h.neighborSet(compo);
                    final int w = extraVertex(sep, h);
                    assert w >= 0;
                    final int v = lg.conv[w];
                    components[v].or(compo);
                }
                final Minor minor1 = new Minor(h, components);
                minor = minor1.composeWith(minor);
                h = minor.getGraph();
                moving = true;
                assert !isFeasible(h, k);
                available = inheritAvailable(available, minor1, null);
                continue;
            }
            final Collection<Edge> rejected = new HashSet<>();
            for (final Edge e : available.toArray(new Edge[0])) {
                available.remove(e);
                final Minor minor1 = minor.contract(e.u, e.v);
                final Graph h1 = minor1.getGraph();
                if (!isFeasible(h1, k)) {
                    final Minor iMinor = minor1.rebase(minor);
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

    private static ArrayList<Edge> inheritAvailable(final Iterable<? extends Edge> available, final Minor minor, final Iterable<? extends Edge> rejected) {
        final Graph h = minor.getGraph();
        final ArrayList<Edge> inherited = new ArrayList<>();
        for (final Edge e : available) {
            final int u = minor.map[e.u];
            final int v = minor.map[e.v];
            if (u != v) {
                inherited.add(new Edge(u, v, h.n));
            }
        }
        if (rejected != null) {
            final Collection<Edge> rejected1 = new HashSet<>();
            for (final Edge e : rejected) {
                final int u = minor.map[e.u];
                final int v = minor.map[e.v];
                assert u != v;
                rejected1.add(new Edge(u, v, h.n));
            }
            inherited.removeAll(rejected1);
        }
        sortAvailable(inherited, h);
        return inherited;
    }

    private static void sortAvailable(final List<? extends Edge> available, final Graph h) {
        final Map<Edge, Integer> valueMap = new HashMap<>();
        for (final Edge e : available) {
            valueMap.put(e, evaluate(e, h));
        }
        available.sort(Comparator.comparingInt(valueMap::get));
    }

}
