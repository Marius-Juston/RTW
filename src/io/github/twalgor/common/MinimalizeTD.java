package io.github.twalgor.common;

import java.util.Collection;
import java.util.HashSet;

public class MinimalizeTD {

    private final Graph g;
    private final TreeDecomposition td;
    private Graph h;

    private MinimalizeTD(Graph g, TreeDecomposition td) {
        this.g = g;
        this.td = td;
    }

    public static TreeDecomposition minimalize(TreeDecomposition td) {
        MinimalizeTD mtd = new MinimalizeTD(td.g, td);
        return mtd.minimalize();
    }

    private static Edge redundantFrom(Iterable<? extends Edge> fills, int v0, XBitSet rem, Graph h) {
        for (Edge f : fills) {
            if (isRedundant(f, v0, rem, h)) {
                return f;
            }
        }
        return null;
    }

    private static boolean isRedundant(Edge f, int v0, XBitSet rem, Graph h) {
        XBitSet cn = h.neighborSet[f.u].intersectWith(h.neighborSet[f.v]);
        cn.and(rem);
        cn.clear(v0);
        if (!cn.isSubset(h.neighborSet[v0])) {
            return false;
        }
        for (int w = cn.nextSetBit(0); 0 <= w; w = cn.nextSetBit(w + 1)) {
            for (int z = cn.nextSetBit(w + 1); 0 <= z; z = cn.nextSetBit(z + 1)) {
                if (!h.areAdjacent(w, z)) {
                    return false;
                }
            }
        }
        return true;
    }

    private TreeDecomposition minimalize() {
        h = g.copy();
        for (XBitSet bag : td.setOfBags()) {
            h.fill(bag);
        }

        Chordal chordal = new Chordal(h);
        chordal.maximalCliques();
        chordal.order();
        int[] ord = chordal.ord;

        h = g.copy();
        triangulate(0, ord, (XBitSet) h.all.clone());
        chordal = new Chordal(h);

        for (XBitSet clique : chordal.maximalCliques()) {
            if (!g.isPMC(clique)) {
                System.out.println("not pmc of g");
                System.out.println(clique);
                System.out.println(g.fullComponents(clique).size() + " full components");
                System.out.println("is cliquish " + g.isCliquish(clique));
            }
        }
        TreeDecomposition td1 = Chordal.chordalToTD(h);
        td1.g = g;
        return td1;
    }

    private void triangulate(int i, int[] ord, XBitSet rem) {
        new Subgraph(h, rem);
        if (i == h.n - 1) {
            return;
        }
        int v0 = ord[i];

        Collection<Edge> fills = new HashSet<>();
        //    XBitSet bag = new XBitSet(td.bags[b]).intersectWith(rem);
        XBitSet nb = h.neighborSet[v0].intersectWith(rem);
        for (int u : nb.toArray()) {
            for (int v : nb.toArray()) {
                if (v <= u) {
                    continue;
                }
                if (!h.areAdjacent(u, v)) {
                    Edge f = new Edge(u, v, h.n);
                    fills.add(f);
                }
            }
        }
        for (Edge f : fills) {
            h.addEdge(f.u, f.v);
        }

        triangulate(i + 1, ord, rem.removeBit(v0));


        while (true) {
            Edge r = redundantFrom(fills, v0, rem, h);
            if (null == r) {
                break;
            }
            fills.remove(r);
            h.removeEdge(r.u, r.v);
        }
        new Subgraph(h, rem);
    }

}
