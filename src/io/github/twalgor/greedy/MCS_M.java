package io.github.twalgor.greedy;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;

import java.util.HashSet;
import java.util.Set;

public class MCS_M {
    private final Graph g;


    public MCS_M(final Graph g) {
        this.g = g;
    }

    private static boolean isLBSimplicial(final int v, final Graph h, final XBitSet removed) {
        final XBitSet sep = h.neighborSet[v].unionWith(removed);
        sep.set(v);
        final Iterable<XBitSet> components = h.separatedComponents(sep);
        for (final XBitSet compo : components) {
            if (!h.isClique(h.neighborSet(compo).subtract(removed))) {
                return false;
            }
        }
        return true;
    }

    public void triangulate() {
        XBitSet removed = new XBitSet(g.n);
        while (removed.cardinality() < g.n) {
//      System.out.println("removed = " + Util.vertexSetToShortString(removed));
            order();
            final XBitSet toRemove = new XBitSet(g.n);
            for (int v = removed.nextClearBit(0); v < g.n; v = removed.nextClearBit(v + 1)) {
                if (isLBSimplicial(v, g, removed)) {
                    toRemove.set(v);
                }
            }
            removed.or(toRemove);
        }
    }

    private void order() {
        Graph h1 = g.copy();
        final int[] ord = new int[g.n];
        final XBitSet[] set = new XBitSet[g.n + 1];
        final XBitSet[] nb = new XBitSet[g.n];
        final XBitSet[] nbOrd = new XBitSet[g.n];
        set[0] = (XBitSet) g.all.clone();
        for (int i = 1; i <= g.n; i++) {
            set[i] = new XBitSet(g.n);
        }
        for (int v = 0; v < g.n; v++) {
            nb[v] = new XBitSet(g.n);
        }

        Set<XBitSet> maxCliques = new HashSet<>();
        Set<XBitSet> minSeps = new HashSet<>();
        int j = 0;
        final XBitSet remaining = (XBitSet) g.all.clone();
        for (int i = g.n - 1; i >= 0; i--) {
            final int v = set[j].nextSetBit(0);
            ord[i] = v;
            nbOrd[i] = nb[v];
            if (i < g.n - 1 && nbOrd[i + 1].cardinality() >= nbOrd[i].cardinality()) {
                maxCliques.add(nbOrd[i + 1].addBit(i + 1).convert(ord));
                minSeps.add(nbOrd[i].convert(ord));
            }

            remaining.clear(v);
            set[nb[v].cardinality()].clear(v);

            final XBitSet nbv = g.neighborSet[v].intersectWith(remaining);
            final int weight0 = nb[v].cardinality();
            final XBitSet passable = new XBitSet(g.n);
            for (int h = 0; h < weight0; h++) {
                passable.or(set[h]);
                final XBitSet reachable = nbv.intersectWith(passable);
                XBitSet toScan = reachable;
                while (!toScan.isEmpty()) {
                    final XBitSet save = (XBitSet) reachable.clone();
                    for (int w = toScan.nextSetBit(0); w > 0; w = toScan.nextSetBit(w + 1)) {
                        reachable.or(g.neighborSet[w].intersectWith(passable));
                        nbv.or(g.neighborSet[w].intersectWith(remaining).subtract(passable));
                    }
                    toScan = reachable.subtract(save);
                }
            }

            for (int w = nbv.nextSetBit(0); w >= 0; w = nbv.nextSetBit(w + 1)) {
                h1.addEdge(w, v);
                set[nb[w].cardinality()].clear(w);
                nb[w].set(i);
                set[nb[w].cardinality()].set(w);
            }
            j++;
            while (j >= 0 && set[j].isEmpty()) {
                j--;
            }
        }
        maxCliques.add(nbOrd[0].addBit(0).convert(ord));
    }


}
