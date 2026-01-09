package io.github.twalgor.safesep;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.XBitSet;
import io.github.twalgor.heap.Heap;
import io.github.twalgor.heap.Queueable;

import java.util.ArrayList;
import java.util.Collection;

public class ContractionLB {
    private final Graph g;
    private final Vertex[] vertex;
    private XBitSet vertices;
    private Minor minor;

    public ContractionLB(Graph g) {
        this.g = g;
        minor = new Minor(g);
        vertex = new Vertex[g.n];
        for (int v = 0; v < g.n; v++) {
            vertex[v] = new Vertex(v, (XBitSet) g.neighborSet[v].clone());
        }
    }


    public int lowerbound() {

        int lowerbound = 0;

        vertices = (XBitSet) g.all.clone();

        Heap heap = new Heap(vertices.cardinality());
        for (int i = vertices.nextSetBit(0); 0 <= i; i = vertices.nextSetBit(i + 1)) {
            heap.add(vertex[i]);
        }

        while (!heap.isEmpty() && vertices.cardinality() > lowerbound + 1) {
            Vertex v0 = (Vertex) heap.removeMin();
            int deg = v0.nb.cardinality();
            Minor boundingMinor;
            if (deg > lowerbound) {
                lowerbound = deg;
                boundingMinor = minor;
            }
            Collection<Vertex> minDegVertices = new ArrayList<>();
            minDegVertices.add(v0);
            while (!heap.isEmpty()) {
                Vertex v = (Vertex) heap.removeMin();
                if (v.nb.cardinality() > deg) {
                    heap.add(v);
                    if (1 == minDegVertices.size()) {
                        lowerbound = v.nb.cardinality();
                        boundingMinor = minor;
                    }
                    break;
                } else {
                    minDegVertices.add(v);
                }
            }

            if (0 == deg) {
                for (Vertex v : minDegVertices) {
                    vertices.clear(v.id);
                }
                continue;
            }

            Vertex best = v0;
            for (Vertex v : minDegVertices) {
                if (v.minCommon() < best.minCommon()) {
                    best = v;
                }
            }
            for (Vertex v : minDegVertices) {
                if (v != best) {
                    heap.add(v);
                }
            }
            int p = best.bestPartner();
            heap.remove(vertex[p]);

            XBitSet affected = best.nb.unionWith(vertex[p].nb);
            affected.clear(best.id);
            affected.clear(p);

            for (int w = affected.nextSetBit(0); 0 <= w;
                 w = affected.nextSetBit(w + 1)) {
                heap.remove(vertex[w]);
            }

            best.contractWith(p);

            for (int w = affected.nextSetBit(0); 0 <= w;
                 w = affected.nextSetBit(w + 1)) {
                heap.add(vertex[w]);
            }

            heap.add(best);
        }
        return lowerbound;
    }

    class Vertex implements Queueable {
        final int id;
        final XBitSet nb;
        int hx;

        Vertex(int id, XBitSet nb) {
            this.id = id;
            this.nb = nb;
        }

        int minCommon() {
            int min = nb.cardinality();
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                if (nb.intersectWith(vertex[w].nb).cardinality() <
                        min) {
                    min = nb.intersectWith(vertex[w].nb).cardinality();
                }
            }
            return min;
        }

        int bestPartner() {
            int best = -1;
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                if (-1 == best ||
                        nb.intersectWith(vertex[w].nb).cardinality() <
                                nb.intersectWith(vertex[best].nb).cardinality()) {
                    best = w;
                }
            }
            return best;
        }

        void contractWith(int partner) {
            vertices.clear(partner);
            nb.or(vertex[partner].nb);
            for (int i = vertex[partner].nb.nextSetBit(0);
                 0 <= i; i = vertex[partner].nb.nextSetBit(i + 1)) {
                vertex[i].nb.clear(partner);
                vertex[i].nb.set(id);
            }
            nb.clear(id);

            int u = minor.map[id];
            int v = minor.map[partner];
            minor = minor.contract(u, v);
        }

        @Override
        public int compareTo(Object x) {
            Vertex v = (Vertex) x;
            if (nb.cardinality() != v.nb.cardinality()) {
                return nb.cardinality() - v.nb.cardinality();
            }
            return id - v.id;
        }

        @Override
        public int getHeapIndex() {
            return hx;
        }

        @Override
        public void setHeapIndex(int i) {
            hx = i;
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof Vertex && 0 == this.compareTo(o);
        }
    }
}
