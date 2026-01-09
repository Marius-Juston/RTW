package io.github.twalgor.greedy;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;
import io.github.twalgor.heap.Heap;
import io.github.twalgor.heap.Queueable;

import java.util.Collection;
import java.util.HashSet;

public class MMAF {
    private final Graph g;
    public int width;
    private XBitSet[] nb;
    private XBitSet removed;

    private boolean debug;

    public MMAF(final Graph g) {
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
        removed = new XBitSet(g.n);
        width = 0;
        while (removed.cardinality() < g.n) {
//      System.out.println("removed = " + Util.vertexSetToShortString(removed));
            order();
            debug = false;
            final XBitSet toRemove = new XBitSet(g.n);
            for (int v = removed.nextClearBit(0); v < g.n; v = removed.nextClearBit(v + 1)) {
                if (debug) {
                    System.out.println("isLBSimplicial " + v + " :" + isLBSimplicial(v, g, removed) +
                            ", removed = " + removed);
                }
                if (isLBSimplicial(v, g, removed)) {
                    toRemove.set(v);
                }
            }
            removed.or(toRemove);
        }
    }

    private void order() {
        final int n = g.n - removed.cardinality();
        final XBitSet remaining = g.all.subtract(removed);
        Heap heap = new Heap(n);

        nb = new XBitSet[g.n];
        final Vertex[] vertex = new Vertex[g.n];
        for (int v = remaining.nextSetBit(0); v >= 0; v = remaining.nextSetBit(v + 1)) {
            nb[v] = g.neighborSet[v].intersectWith(remaining);
        }

        for (int v = remaining.nextSetBit(0); v >= 0; v = remaining.nextSetBit(v + 1)) {
            vertex[v] = new Vertex(v);
            vertex[v].evaluate();
            heap.add(vertex[v]);
        }

        final Collection<Integer> safeVertices = new HashSet<>();

        int[] ord = new int[n];
        int[] parent = new int[g.n];
        for (int v = remaining.nextSetBit(0); v >= 0; v = remaining.nextSetBit(v + 1)) {
            parent[v] = v;
        }

//    debug = true;
        while (!remaining.isEmpty()) {
            if (debug) {
                System.out.println(remaining.cardinality() + " remaining out of " + g.n);
            }
            for (final int vSafe : safeVertices) {
                if (debug) {
                    System.out.println("vSafe = " + vSafe);
                }
                if (nb[vSafe].cardinality() > width) {
                    width = nb[vSafe].cardinality();
                }
                heap.remove(vertex[vSafe]);
                for (int v = nb[vSafe].nextSetBit(0); v >= 0;
                     v = nb[vSafe].nextSetBit(v + 1)) {
                    nb[v].clear(vSafe);
                }
                for (int v = nb[vSafe].nextSetBit(0); v >= 0;
                     v = nb[vSafe].nextSetBit(v + 1)) {
                    heap.remove(vertex[v]);
                    vertex[v].evaluate();
                    heap.add(vertex[v]);
                }
                ord[n - remaining.cardinality()] = vSafe;
                remaining.clear(vSafe);
            }
            safeVertices.clear();

            if (remaining.isEmpty()) {
                break;
            }

            final Vertex vMin = (Vertex) heap.removeMin();

            if (debug) {
                System.out.println("vMin = " + vMin +
                        ", nb = " + nb[vMin.id]);
            }

            if (nb[vMin.id].cardinality() > width) {
                width = nb[vMin.id].cardinality();
            }

            ord[n - remaining.cardinality()] = vMin.id;

            remaining.clear(vMin.id);

            final Iterable<XBitSet> components =
                    g.separatedComponents(nb[vMin.id].unionWith(g.all.subtract(remaining)));
            for (final XBitSet compo : components) {
                if (debug) {
                    System.out.println("compo: " + compo);
                }
            }

            for (final XBitSet compo : components) {
                if (debug) {
                    System.out.println("filling " +
                            g.neighborSet(compo).intersectWith(remaining) + " of " + compo + " for " + vMin.id);
                }
                g.fill(g.neighborSet(compo).intersectWith(remaining));
            }

            for (int v = nb[vMin.id].nextSetBit(0); v >= 0; v = nb[vMin.id].nextSetBit(v + 1)) {
                nb[v].clear(vMin.id);
            }

            final XBitSet affected = (XBitSet) nb[vMin.id].clone();

            for (int v = nb[vMin.id].nextSetBit(0); v >= 0; v = nb[vMin.id].nextSetBit(v + 1)) {
                final XBitSet missing = nb[vMin.id].subtract(nb[v]);
                missing.clear(v);
                for (int w = missing.nextSetBit(v + 1); w >= 0; w = missing.nextSetBit(w + 1)) {
                    nb[v].set(w);
                    nb[w].set(v);
                    affected.or(nb[v].intersectWith(nb[w]));
                }
            }

            assert nb[vMin.id].isSubset(remaining);

            for (int v = affected.nextSetBit(0); v >= 0;
                 v = affected.nextSetBit(v + 1)) {
                heap.remove(vertex[v]);
            }
            for (int v = affected.nextSetBit(0); v >= 0;
                 v = affected.nextSetBit(v + 1)) {
                vertex[v].evaluate();
            }
            for (int v = affected.nextSetBit(0); v >= 0;
                 v = affected.nextSetBit(v + 1)) {
                heap.add(vertex[v]);
            }

            for (int v = nb[vMin.id].nextSetBit(0); v >= 0;
                 v = nb[vMin.id].nextSetBit(v + 1)) {
                if (nb[v].isSubset(nb[vMin.id])) {
                    safeVertices.add(v);
                    parent[v] = vMin.id;
                }
            }
        }
    }


    class Vertex implements Queueable {
        final int id;
        int degree;
        int nFill;
        int hx;

        Vertex(final int id) {
            this.id = id;
        }

        void evaluate() {
            degree = nb[id].cardinality();
            nFill = 0;
            for (int v = nb[id].nextSetBit(0); v >= 0; v = nb[id].nextSetBit(v + 1)) {
                nFill += (nb[id].subtract(nb[v]).cardinality() - 1);
            }
            nFill /= 2;
        }

        @Override
        public int compareTo(final Object x) {
            final Vertex v = (Vertex) x;
            if (degree == 0 && v.degree != 0) {
                return -1;
            }
            if (v.degree == 0 && degree != 0) {
                return 1;
            }
            if (nFill * v.degree == v.nFill * degree) {
                return id - v.id;
            }
            return nFill * v.degree - v.nFill * degree;
        }

        @Override
        public boolean equals(final Object o) {
            return compareTo(o) == 0;
        }

        @Override
        public String toString() {
            return id + ":" + degree + "," + nFill;
        }

        @Override
        public int getHeapIndex() {
            return hx;
        }

        @Override
        public void setHeapIndex(final int i) {
            hx = i;
        }
    }

}
