package io.github.twalgor.safesep;

import io.github.twalgor.common.*;
import io.github.twalgor.greedy.MMAF;

import java.util.ArrayList;
import java.util.Collection;

public class SafeSepDecomposition {
    //  static final boolean TRACE = true;
    private static final int DEFF_BOUND_FOR_BACKTRACK = 2;
    private final Graph g;
    private final Method method;

    public SafeSepDecomposition(Graph g) {
        this(g, Method.greedyAndBacktrack);
    }

    private SafeSepDecomposition(Graph g, Method method) {
        this.g = g;
        this.method = method;
    }

    private static XBitSet subtree(Graph tree, XBitSet nodes, int b1, int b2) {
        Iterable<XBitSet> subtrees = tree.componentsOf(nodes.removeBit(b2));
        for (XBitSet subtree : subtrees) {
            if (subtree.get(b1)) {
                return subtree;
            }
        }

        return null;
    }

    private static TreeDecomposition greedyDecomposition(Graph g) {
        Graph t = g.copy();
        MMAF mmaf = new MMAF(t);
        mmaf.triangulate();
        TreeDecomposition td = Chordal.chordalToTD(t);
        td.g = g;
        return td;
    }

    private static int lowerbound(Graph f) {
        ContractionLB clb = new ContractionLB(f);
        return clb.lowerbound();
    }

    public TreeDecomposition decomposeSafe() {
        TreeDecomposition td = greedyDecomposition(g);
        Graph tree = td.toTree();
        XBitSet nodes = XBitSet.all(td.nb + 1).removeBit(0);

        Collection<Edge> safeEdges = new ArrayList<>();
        XBitSet criticals = new XBitSet();
        if (Method.acOnly != this.method) {
            int lb = lowerbound(g);
            for (int b : nodes.toArray()) {
                if (td.bags[b].length >= lb + 1) {
                    criticals.set(b);
                }
            }
        }

        Edge[] treeEdges = tree.edgeArray();

//    System.out.println(treeEdges.length + " edges for td.nb " + td.nb);
        for (Edge te : treeEdges) {
            int b1 = te.u;
            int b2 = te.v;
            XBitSet separator = td.bagAt(b1).intersectWith(td.bagAt(b2));
            if (g.isAlmostClique(separator)) {
                safeEdges.add(te);
                continue;
            }
            if (Method.acOnly == this.method) {
                continue;
            }
            XBitSet subtree1 = subtree(tree, nodes, b1, b2);
            XBitSet subtree2 = subtree(tree, nodes, b2, b1);

            if (!subtree1.intersects(criticals)) {
                RootedMinorInstance rmi1 = new RootedMinorInstance(b2, td, subtree1);
                if (rmi1.isSafe()) {
                    safeEdges.add(te);
                }
            } else if (!subtree2.intersects(criticals)) {
                RootedMinorInstance rmi2 = new RootedMinorInstance(b1, td, subtree2);
                if (rmi2.isSafe()) {
                    safeEdges.add(te);
                }
            }
        }

//    System.out.println(safeEdges.size() + " safe edges");

        Graph forest = tree.copy();
        for (Edge e : safeEdges) {
            forest.removeEdge(e.u, e.v);
        }
        ArrayList<XBitSet> trees = forest.componentsOf(nodes);

        TreeDecomposition safeSepDec = new TreeDecomposition(0, 0, g);

        int[] map = new int[td.nb + 1];
        for (int i = 0; i < trees.size(); i++) {
            XBitSet t = trees.get(i);
            XBitSet bag = td.unionBags(t);
            int b = safeSepDec.addBag(bag.toArray());

            for (int b1 : t.toArray()) {
                map[b1] = b;
            }
        }

        for (int b = 1; b <= safeSepDec.nb; b++) {
            XBitSet t = trees.get(b - 1);
            for (int b1 : t.toArray()) {
                for (int b2 : tree.neighborSet[b1].toArray()) {
                    int b3 = map[b2];
                    if (b3 > b) {
                        safeSepDec.addEdge(b, b3);
                    }
                }
            }
        }
        return safeSepDec;
    }

    enum Method {acOnly, greedy, greedyAndBacktrack}

    class RootedMinorInstance {
        final int b;
        final Subgraph sub;
        final Graph h;
        final XBitSet root;
        int b0;

        RootedMinorInstance(int b, TreeDecomposition td, XBitSet subtree) {
            this.b = b;
            XBitSet component = td.unionBags(subtree).subtract(td.bagAt(b));
            XBitSet separator = g.neighborSet(component);
            XBitSet vs = component.unionWith(separator);
            sub = new Subgraph(g, vs);
            h = sub.h;
            root = separator.convert(sub.conv);


            Graph tree = td.toTree();
            XBitSet nbb = tree.neighborSet[b].intersectWith(subtree);

            b0 = nbb.nextSetBit(0);
        }

        boolean isSafe() {
            if (h.isAlmostClique(root)) {
                return true;
            }
            switch (method) {
                case acOnly:
                    return false;
                case greedy:
                case greedyAndBacktrack:
                    RootedMinorGreedy rmg = new RootedMinorGreedy(h, root);
                    Minor minor = rmg.contract();
                    Graph f = minor.getGraph();
                    boolean safe = f.numberOfEdges() == f.n * (h.n - 1) / 2;
                    if (safe || Method.greedy == SafeSepDecomposition.this.method) {
                        return safe;
                    }

                    if (DEFF_BOUND_FOR_BACKTRACK >= this.deff(this.h)) {

                        RootedMinorBoundedDepthBacktrack rmbdb =
                                new RootedMinorBoundedDepthBacktrack(h, root);
                        safe = rmbdb.hasCliqueMinor();
                        return safe;
                    } else {
                        return false;
                    }
            }

            return false;
        }

        int deff(Graph h) {
            return h.n * (h.n - 1) / 2 - h.numberOfEdges();
        }

        @Override
        public String toString() {
            Subgraph sub = new Subgraph(h, root);
            Graph f = sub.h;
            int missings = f.n * (f.n - 1) / 2 - f.numberOfEdges();
            return "RMI b: " + b + " b0 " + b0 +
                    " h.n " + h.n + " root " + root + " missings " + missings;
        }
    }

}
