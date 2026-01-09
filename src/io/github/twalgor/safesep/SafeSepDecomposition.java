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

    public SafeSepDecomposition(final Graph g) {
        this(g, Method.greedyAndBacktrack);
    }

    private SafeSepDecomposition(final Graph g, final Method method) {
        this.g = g;
        this.method = method;
    }

    private static XBitSet subtree(final Graph tree, final XBitSet nodes, final int b1, final int b2) {
        final Iterable<XBitSet> subtrees = tree.componentsOf(nodes.removeBit(b2));
        for (final XBitSet subtree : subtrees) {
            if (subtree.get(b1)) {
                return subtree;
            }
        }
        assert false;
        return null;
    }

    private static TreeDecomposition greedyDecomposition(final Graph g) {
        final Graph t = g.copy();
        final MMAF mmaf = new MMAF(t);
        mmaf.triangulate();
        final TreeDecomposition td = Chordal.chordalToTD(t);
        td.g = g;
        return td;
    }

    private static int lowerbound(final Graph f) {
        final ContractionLB clb = new ContractionLB(f);
        return clb.lowerbound();
    }

    public TreeDecomposition decomposeSafe() {
        final TreeDecomposition td = greedyDecomposition(g);
        final Graph tree = td.toTree();
        final XBitSet nodes = XBitSet.all(td.nb + 1).removeBit(0);

        final Collection<Edge> safeEdges = new ArrayList<>();
        final XBitSet criticals = new XBitSet();
        if (method != Method.acOnly) {
            final int lb = lowerbound(g);
            for (final int b : nodes.toArray()) {
                if (td.bags[b].length >= lb + 1) {
                    criticals.set(b);
                }
            }
        }

        final Edge[] treeEdges = tree.edgeArray();

//    System.out.println(treeEdges.length + " edges for td.nb " + td.nb);
        for (final Edge te : treeEdges) {
            final int b1 = te.u;
            final int b2 = te.v;
            final XBitSet separator = td.bagAt(b1).intersectWith(td.bagAt(b2));
            if (g.isAlmostClique(separator)) {
                safeEdges.add(te);
                continue;
            }
            if (method == Method.acOnly) {
                continue;
            }
            final XBitSet subtree1 = subtree(tree, nodes, b1, b2);
            final XBitSet subtree2 = subtree(tree, nodes, b2, b1);

            if (!subtree1.intersects(criticals)) {
                final RootedMinorInstance rmi1 = new RootedMinorInstance(b2, td, subtree1);
                if (rmi1.isSafe()) {
                    safeEdges.add(te);
                }
            } else if (!subtree2.intersects(criticals)) {
                final RootedMinorInstance rmi2 = new RootedMinorInstance(b1, td, subtree2);
                if (rmi2.isSafe()) {
                    safeEdges.add(te);
                }
            }
        }

//    System.out.println(safeEdges.size() + " safe edges");

        final Graph forest = tree.copy();
        for (final Edge e : safeEdges) {
            forest.removeEdge(e.u, e.v);
        }
        final ArrayList<XBitSet> trees = forest.componentsOf(nodes);

        final TreeDecomposition safeSepDec = new TreeDecomposition(0, 0, g);

        final int[] map = new int[td.nb + 1];
        for (int i = 0; i < trees.size(); i++) {
            final XBitSet t = trees.get(i);
            final XBitSet bag = td.unionBags(t);
            final int b = safeSepDec.addBag(bag.toArray());
            assert b == i + 1;
            for (final int b1 : t.toArray()) {
                map[b1] = b;
            }
        }

        for (int b = 1; b <= safeSepDec.nb; b++) {
            final XBitSet t = trees.get(b - 1);
            for (final int b1 : t.toArray()) {
                for (final int b2 : tree.neighborSet[b1].toArray()) {
                    final int b3 = map[b2];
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

        RootedMinorInstance(final int b, final TreeDecomposition td, final XBitSet subtree) {
            this.b = b;
            final XBitSet component = td.unionBags(subtree).subtract(td.bagAt(b));
            final XBitSet separator = g.neighborSet(component);
            final XBitSet vs = component.unionWith(separator);
            sub = new Subgraph(g, vs);
            h = sub.h;
            root = separator.convert(sub.conv);


            final Graph tree = td.toTree();
            final XBitSet nbb = tree.neighborSet[b].intersectWith(subtree);
            assert nbb.cardinality() == 1;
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
                    final RootedMinorGreedy rmg = new RootedMinorGreedy(h, root);
                    final Minor minor = rmg.contract();
                    final Graph f = minor.getGraph();
                    boolean safe = f.numberOfEdges() == f.n * (h.n - 1) / 2;
                    if (safe || method == Method.greedy) {
                        return safe;
                    }

                    if (deff(h) <= DEFF_BOUND_FOR_BACKTRACK) {
                        assert root.isSubset(h.all);
                        final RootedMinorBoundedDepthBacktrack rmbdb =
                                new RootedMinorBoundedDepthBacktrack(h, root);
                        safe = rmbdb.hasCliqueMinor();
                        return safe;
                    } else {
                        return false;
                    }
            }
            assert false;
            return false;
        }

        int deff(final Graph h) {
            return h.n * (h.n - 1) / 2 - h.numberOfEdges();
        }

        @Override
        public String toString() {
            final Subgraph sub = new Subgraph(h, root);
            final Graph f = sub.h;
            final int missings = f.n * (f.n - 1) / 2 - f.numberOfEdges();
            return "RMI b: " + b + " b0 " + b0 +
                    " h.n " + h.n + " root " + root + " missings " + missings;
        }
    }

}
