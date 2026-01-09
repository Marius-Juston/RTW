package io.github.twalgor.common;

import java.util.Collection;
import java.util.HashSet;

public class MinimalizeTD {

    private final Graph g;
    private final TreeDecomposition td;
    private Graph h;

    private MinimalizeTD(final Graph g, final TreeDecomposition td) {
        this.g = g;
        this.td = td;
    }

    public static TreeDecomposition minimalize(final TreeDecomposition td) {
        final MinimalizeTD mtd = new MinimalizeTD(td.g, td);
        return mtd.minimalize();
    }

    private static Edge redundantFrom(final Iterable<? extends Edge> fills, final int v0, final XBitSet rem, final Graph h) {
        for (final Edge f : fills) {
            if (isRedundant(f, v0, rem, h)) {
                return f;
            }
        }
        return null;
    }

    private static boolean isRedundant(final Edge f, final int v0, final XBitSet rem, final Graph h) {
        final XBitSet cn = h.neighborSet[f.u].intersectWith(h.neighborSet[f.v]);
        cn.and(rem);
        cn.clear(v0);
        if (!cn.isSubset(h.neighborSet[v0])) {
            return false;
        }
        for (int w = cn.nextSetBit(0); w >= 0; w = cn.nextSetBit(w + 1)) {
            for (int z = cn.nextSetBit(w + 1); z >= 0; z = cn.nextSetBit(z + 1)) {
                if (!h.areAdjacent(w, z)) {
                    return false;
                }
            }
        }
        return true;
    }

    private TreeDecomposition minimalize() {
        h = g.copy();
        for (final XBitSet bag : td.setOfBags()) {
            h.fill(bag);
        }

        Chordal chordal = new Chordal(h);
        final XBitSet largest = XBitSet.largest(chordal.maximalCliques());
        assert largest.cardinality() <= td.width + 1 : largest;
        chordal.order();
        final int[] ord = chordal.ord;

        h = g.copy();
        triangulate(0, ord, (XBitSet) h.all.clone());
        assert h.isChordal();
        chordal = new Chordal(h);

        assert chordal.isMinimalTriangulationOf(g);
        for (final XBitSet clique : chordal.maximalCliques()) {
            if (!g.isPMC(clique)) {
                System.out.println("not pmc of g");
                System.out.println(clique);
                System.out.println(g.fullComponents(clique).size() + " full components");
                System.out.println("is cliquish " + g.isCliquish(clique));
            }
            assert g.isPMC(clique);
        }
        final TreeDecomposition td1 = Chordal.chordalToTD(h);
        for (final XBitSet bag : td1.setOfBags()) {
            assert g.isPMC(bag);
        }
        td1.g = g;
        assert td1.width <= td.width : td1.width + " " + td.width;
        return td1;
    }

    private void triangulate(final int i, final int[] ord, final XBitSet rem) {
        final Subgraph sub0 = new Subgraph(h, rem);
        if (i == h.n - 1) {
            return;
        }
        final int v0 = ord[i];

        final Collection<Edge> fills = new HashSet<>();
        //    XBitSet bag = new XBitSet(td.bags[b]).intersectWith(rem);
        final XBitSet nb = h.neighborSet[v0].intersectWith(rem);
        assert nb.cardinality() <= td.width;
        for (final int u : nb.toArray()) {
            for (final int v : nb.toArray()) {
                if (v <= u) {
                    continue;
                }
                if (!h.areAdjacent(u, v)) {
                    final Edge f = new Edge(u, v, h.n);
                    fills.add(f);
                }
            }
        }
        for (final Edge f : fills) {
            h.addEdge(f.u, f.v);
        }

        triangulate(i + 1, ord, rem.removeBit(v0));


        while (true) {
            final Edge r = redundantFrom(fills, v0, rem, h);
            if (r == null) {
                break;
            }
            fills.remove(r);
            h.removeEdge(r.u, r.v);
        }
        final Subgraph sub = new Subgraph(h, rem);
        assert sub.h.isChordal();
        final Chordal chordal1 = new Chordal(sub.h);
        assert chordal1.isMinimalTriangulationOf(sub0.h);
    }

}
