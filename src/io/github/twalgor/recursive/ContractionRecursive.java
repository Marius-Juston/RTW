package io.github.twalgor.recursive;

import io.github.twalgor.btdp.Value;
import io.github.twalgor.common.*;
import io.github.twalgor.greedy.MMAF;
import io.github.twalgor.improver.PIDImprover;
import io.github.twalgor.improver.PIDIterative;
import io.github.twalgor.lb.NaiveContractionLB;
import io.github.twalgor.safesep.RootedMinorBoundedDepthBacktrack;
import io.github.twalgor.safesep.RootedMinorGreedy;
import io.github.twalgor.ulb.SemiPIDConstr;

import java.util.*;

public class ContractionRecursive {
    public static final int UNIT_BUDGET_UB = 100;
    public static final int N_CONDUCIVES_RATIO = 10;
    private static long t0;
    private final Graph g;
    public Minor obs;
    private Node root;
    private int kTarget;
    private int gLB;

    public ContractionRecursive(final Graph g) {
        this.g = g;

        if (t0 == 0L) {
            t0 = System.currentTimeMillis();
        }
    }


    private static TreeDecomposition greedyDecomposition(final Graph h) {
        final Graph h1 = h.copy();
        final MMAF mmaf = new MMAF(h1);
        mmaf.triangulate();
        final TreeDecomposition td = Chordal.chordalToTD(h1);
        td.g = h;
        return td;
    }

    public TreeDecomposition decompose() {
        computeWidth();
        return root.aDecomposition();
    }

    private void computeWidth() {
        final NaiveContractionLB nclb = new NaiveContractionLB(g);
        nclb.lowerBound();
        gLB = nclb.lb;
        obs = nclb.obs;
        assert obs != null;

        final TreeDecomposition td = greedyDecomposition(g);

        final PIDImprover pidimp = new PIDImprover(g, td.setOfBags());
        Value val = pidimp.opt;

        while (true) {
            pidimp.improve(UNIT_BUDGET_UB * 10);
            if (pidimp.opt.compareTo(val) >= 0) {
                break;
            }
            val = pidimp.opt;
        }

        kTarget = val.width - 1;
        final PIDIterative pidi = new PIDIterative(g, kTarget);
        pidi.importPMCs(pidimp.pmcs());

        root = new Node(g, pidi);

        while (root.ub() > gLB) {
            improveUB();
            kTarget = root.ub() - 1;
        }
    }

    private void improveUB() {
        root.improveUB();
    }

    static class EdgeValue implements Comparable<EdgeValue> {
        final Edge edge;
        final Graph h;
        int nMiss1;
        int deg1;
        int nMiss2;
        int deg2;

        EdgeValue(final Edge edge, final Graph h) {
            this.edge = edge;
            this.h = h;
        }

        static int compare(final int nMiss1, final int deg1, final int nMiss2, final int deg2) {
            if (nMiss1 * deg2 == nMiss2 * deg1) {
                return deg1 - deg2;
            } else {
                return nMiss1 * deg2 - nMiss2 * deg1;
            }
        }

        static int nMissings(final int u, final int v, final Graph h) {
            int count = 0;
            final XBitSet nb = h.neighborSet[u].removeBit(v);
            for (int w = nb.nextSetBit(0); w >= 0; w = nb.nextSetBit(w + 1)) {
                count += nb.subtract(h.neighborSet[w]).cardinality() - 1;
            }
            assert count % 2 == 0;
            return count / 2;
        }

        void evaluate() {
            final int du = h.neighborSet[edge.u].cardinality();
            final int dv = h.neighborSet[edge.v].cardinality();
            final int mu = nMissings(edge.u, edge.v, h);
            final int mv = nMissings(edge.v, edge.u, h);
            if (compare(mu, du, mv, dv) < 0) {
                deg1 = du;
                nMiss1 = mu;
                deg2 = dv;
                nMiss2 = mv;
            } else {
                deg1 = dv;
                nMiss1 = mv;
                deg2 = du;
                nMiss2 = mu;
            }
        }

        @Override
        public int compareTo(final EdgeValue ev) {
            final int c = compare(nMiss1, deg1, ev.nMiss1, ev.deg1);
            if (c != 0) {
                return c;
            } else {
                return compare(nMiss2, deg2, ev.nMiss2, ev.deg2);
            }
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof EdgeValue && compareTo((EdgeValue) o) == 0;
        }
    }

    class Node {
        Node parent;
        Minor iMinor;
        Minor minor;
        Graph h;
        Node child;
        PIDIterative pidi;

        TreeDecomposition td;
        ArrayList<Edge> availables;
        Map<Edge, Node> reducerMap;
        int nChild;

        Node(final Graph g, final PIDIterative pidi) {
            h = g;
            minor = new Minor(g);
            this.pidi = pidi;
            td = pidi.getTD();
            availables = g.edgeList();
            sortAvailables();
            reducerMap = new HashMap<>();
        }

        Node(final Node parent, final Edge e) {
            this.parent = parent;
            assert parent.h.areAdjacent(e.u, e.v);
            iMinor = new Minor(parent.h);
            iMinor = iMinor.contract(e.u, e.v);
            h = iMinor.getGraph();
            verifyMinor(iMinor, parent.h, h);
            minor = iMinor.composeWith(parent.minor);
            initialBounds();
            inheritAvailables();
        }

        Node(final Node parent, final Edge e, final Node ancestor) {
            this.parent = parent;
            assert parent.h.areAdjacent(e.u, e.v);
            iMinor = new Minor(parent.h);
            iMinor = iMinor.contract(e.u, e.v);
            h = iMinor.getGraph();
            verifyMinor(iMinor, parent.h, h);
            minor = iMinor.composeWith(parent.minor);
            inheritPMCs(ancestor);
        }

        Node(final Node parent, final Block safeBlock) {
            this.parent = parent;
            iMinor = new Minor(parent.h);
            for (final Edge e : safeBlock.contractions) {
                iMinor = iMinor.contract(iMinor.map[e.u], iMinor.map[e.v]);
            }
            h = iMinor.getGraph();
            verifyMinor(iMinor, parent.h, h);
            minor = iMinor.composeWith(parent.minor);
            initialBounds();
            assert td != null;
            inheritAvailables();
        }

        int ub() {
            if (this == root) {
                return pidi.width();
            }
            if (pidi != null && pidi.width() < root.ub()) {
                return pidi.width();
            } else {
                return root.ub();
            }
        }

        void verifyMinor(final Minor minor, final Graph h1, final Graph h2) {
            for (int v = 0; v < h1.n; v++) {
                final int u = minor.map[v];
                assert u >= 0 && u < h2.n;
            }
        }

        void initialBounds() {
            final ContractionBT cbt = new ContractionBT(parent.h, iMinor, parent.pidi.pmcs());
            td = cbt.firstTD();
            td = MinimalizeTD.minimalize(td);
            final Set<XBitSet> pmcs = td.setOfBags();
            pidi = new PIDIterative(h, kTarget);
            pidi.importPMCs(pmcs);
            if (ub() < root.ub()) {
            }
        }


        void inheritPMCs(final Node node) {
            assert node.pidi != null;

            final Minor minor1 = minor.rebase(node.minor);
            Set<XBitSet> pmcs1 = node.pidi.pmcs();
            if (pmcs1.size() > h.n * N_CONDUCIVES_RATIO) {
                pmcs1 = node.pidi.conducives(h.n * N_CONDUCIVES_RATIO);
            }
            final ContractionBT cbt = new ContractionBT(node.h, minor1, pmcs1);

            final Collection<XBitSet> pmcs = new HashSet<>();
            TreeDecomposition td = cbt.firstTD();
            while (td != null) {
                td = MinimalizeTD.minimalize(td);
                pmcs.addAll(td.setOfBags());
                td = cbt.anotherTD();
            }
            if (pidi == null) {
                pidi = new PIDIterative(h, kTarget);
            }
            pidi.importPMCs(pmcs);
        }


        void inheritAvailables() {
            reducerMap = new HashMap<>();
            for (final Map.Entry<Edge, Node> entry : parent.reducerMap.entrySet()) {
                final Edge e = entry.getKey();
                final int u = iMinor.map[e.u];
                final int v = iMinor.map[e.v];
                final Edge e1 = new Edge(u, v, h.n);
                assert 0 <= u && u < h.n && 0 <= v && v < h.n : u + ", " + v + ": " + h.n;
                reducerMap.put(e1, entry.getValue());
            }

            final Set<Edge> inherited = new HashSet<>();
            for (final Edge e : parent.availables) {
                final int u = iMinor.map[e.u];
                final int v = iMinor.map[e.v];
                if (u != v) {
                    assert 0 <= u && u < h.n && 0 <= v && v < h.n : u + ", " + v + ": " + h.n +
                            " " + e.u + ", " + e.v + " : " + parent.h.n;
                    final Edge e1 = new Edge(u, v, h.n);
                    if (reducerMap.get(e1) == null) {
                        inherited.add(e1);
                    }
                }
            }
            availables = new ArrayList<>(inherited);
            sortAvailables();
        }

        void sortAvailables() {
            final Map<Edge, EdgeValue> evalMap = new HashMap<>();
            for (final Edge e : availables) {
                final EdgeValue ev = new EdgeValue(e, h);
                ev.evaluate();
                evalMap.put(e, ev);
            }
            availables.sort(Comparator.comparing(evalMap::get));
        }

        void importFrom(final Node node) {
            final Minor minor1 = node.minor.rebase(minor);
            final UncontractionBT ubt = new UncontractionBT(h, minor1,
                    node.pidi.conducives(h.n * N_CONDUCIVES_RATIO));
            final int oldUB = ub();
            TreeDecomposition td1 = ubt.firstTD();

            if (td1 == null) {
                return;
            }
            while (td1 != null) {
                final Graph cg = h.copy();
                for (final XBitSet bag : td1.setOfBags()) {
                    cg.fill(bag);
                }
                final SemiPIDConstr spidIncr = new SemiPIDConstr(h, cg);
                spidIncr.decideWidth();
                final Set<XBitSet> pmcs = spidIncr.usefulPMCs();
                pidi.importPMCs(pmcs);
                if (ub() < oldUB) {
                    return;
                }
                td1 = ubt.anotherTD();
            }
            ub();
        }

        void improveUB() {
            if (ub() <= kTarget) {
                return;
            }

            final Block safe = findSafeBlock();
            if (safe != null) {
                processSafeSeparator(safe);
                return;
            }

            if (ub() <= kTarget) {
                return;
            }

            for (final Map.Entry<Edge, Node> entry : reducerMap.entrySet()) {
                final Edge e = entry.getKey();
                if (e.u == e.v) {
                    final Node node = entry.getValue();
                    assert node.minor.isAnUncontractionOf(minor);
                    inheritPMCs(node);
                    assert ub() < root.ub();
                    return;
                }

                final Node child = new Node(this, e, entry.getValue());
                importFrom(child);
                if (ub() <= kTarget) {
                    return;
                }
            }

            nChild = 0;
            while (!availables.isEmpty()) {
                final Edge e = availables.get(0);
                availables.remove(e);
                child = new Node(this, e);
                child.improveUB();
                assert child.ub() <= kTarget || gLB == root.ub();
                if (gLB == root.ub()) {
                    return;
                }
                nChild++;
                reducerMap.put(e, child);

                assert child.pidi != null;
                importFrom(child);

                if (ub() <= kTarget) {
                    return;
                }
                pidi.improve(UNIT_BUDGET_UB * nChild);
                if (ub() <= kTarget) {
                    return;
                }
            }

            pidi.finish();

            if (ub() <= kTarget) {
                return;
            }

            gLB = kTarget + 1;
            obs = minor;
        }


        void processSafeSeparator(final Block block) {

            child = new Node(this, block);
            assert child.td != null;
            final XBitSet sep = block.separator.convert(child.iMinor.map);
            assert child.h.isClique(sep);

            child.improveUB();

            if (child.ub() == root.ub()) {
                assert child.ub() == gLB;
                return;
            }

            final Set<XBitSet> pmcs = importPMCsViaSafeSep(child, block);
            pidi = new PIDIterative(h, kTarget);
            pidi.importPMCs(pmcs);
            assert ub() == child.ub();
        }


        Block findSafeBlock() {
            for (int v = 0; v < h.n; v++) {
                final Block block = blockOn(v);
                if (block == null) {
                    continue;
                }
                if (block.separator.cardinality() +
                        block.component.cardinality() <= gLB + 1 &&
                        block.def == 0) {
                    block.getContractions();
                    return block;
                }
            }

            final Graph treeOfTD = td.toTree();
            final XBitSet treeNodes = treeOfTD.all.removeBit(0);
            final XBitSet largeNodes = new XBitSet();
            for (final int b : treeNodes.toArray()) {
                if (td.bagAt(b).cardinality() > gLB) {
                    largeNodes.set(b);
                }
            }
            final XBitSet smalls = treeNodes.subtract(largeNodes);
            for (final int b : smalls.toArray()) {
                final Iterable<XBitSet> subtrees = treeOfTD.componentsOf(treeNodes.removeBit(b));
                for (final XBitSet subtree : subtrees) {
                    if (!subtree.intersects(largeNodes)) {
                        final Block block = new Block(td, b, subtree);
                        if (block.def == 0) {
                            block.getContractions();
                            return block;
                        }
                    }
                }
            }
            return null;
        }


        TreeDecomposition aDecomposition() {
            return pidi.getTD();
        }

        Block blockOn(final int v) {
            final XBitSet sep = h.neighborSet[v];
            final Iterable<XBitSet> components = h.separatedComponents(sep.addBit(v));
            for (final XBitSet compo : components) {
                final XBitSet sep1 = h.neighborSet(compo);
                if (sep1.equals(sep)) {
                    return new Block(sep, new XBitSet(new int[]{v}));
                }
                final Iterable<XBitSet> fulls = h.fullComponents(sep1);
                for (final XBitSet full : fulls) {
                    if (full.get(v)) {
                        if (full.nextSetBit(0) == v &&
                                h.isClique(full) &&
                                h.isBiclique(sep1, full)) {
                            return new Block(sep1, full);
                        } else {
                            return null;
                        }
                    }
                }
            }
            return null;
        }

        Set<XBitSet> importPMCsViaSafeSep(final Node child, final Block block) {
            final int[] map = inversionMap(child.iMinor, h.all.subtract(block.component));
            final Set<XBitSet> imported = new HashSet<>();
            for (final XBitSet pmc : child.pidi.pmcs()) {
                assert child.h.isPMC(pmc);
                assert h.isPMC(pmc.convert(map));

                imported.add(pmc.convert(map));
            }
            final Set<XBitSet> fromBlock = block.pmcsForComponent();
            for (final XBitSet pmc : fromBlock) {
                assert pmc.cardinality() <= gLB + 1;
                assert h.isPMC(pmc);
            }

            imported.addAll(fromBlock);
            return imported;
        }

        int[] inversionMap(final Minor iMinor, final XBitSet scope) {
            final int[] map = new int[iMinor.m];
            Arrays.fill(map, -1);
            for (int v = 0; v < iMinor.m; v++) {
                final XBitSet compo = iMinor.components[v];
                for (int w = scope.nextSetBit(0); w >= 0; w = scope.nextSetBit(w + 1)) {
                    if (compo.get(w)) {
                        map[v] = w;
                        break;
                    }
                }
                assert map[v] >= 0;
            }
            return map;
        }


        @Override
        public String toString() {
            final StringBuilder sb = new StringBuilder();
            sb.append("Node n ").append(h.n).append(" nChild ").append(nChild).append(" gLB ").append(gLB).append(", ub ").append(ub()).append(" kTarget ").append(kTarget);
            sb.append(" pmcs ").append(pidi.pmcMap.size());
            if (availables != null) {
                sb.append(" availabes ").append(availables.size());
            }
            return sb.toString();
        }

        class Block implements Comparable<Block> {
            final XBitSet separator;
            XBitSet component;
            TreeDecomposition td;
            XBitSet treeCompo;
            Subgraph sub;
            Minor rMinor;
            int def;
            Set<Edge> contractions;

            Block(final XBitSet separator, final XBitSet component) {
                this.separator = separator;
                this.component = component;
                final XBitSet closure = component.unionWith(separator);
                sub = new Subgraph(h, closure);
                final RootedMinorGreedy rmg = new RootedMinorGreedy(sub.h, separator.convert(sub.conv));

                rMinor = rmg.contract();

                final int n = separator.cardinality();
                assert rMinor.m == n;
                int m = rMinor.getGraph().numberOfEdges();
                def = n * (n - 1) / 2 - m;
                if (def > 0 && def <= 2) {
                    final RootedMinorBoundedDepthBacktrack rmbt =
                            new RootedMinorBoundedDepthBacktrack(sub.h, separator.convert(sub.conv));
                    rmbt.hasCliqueMinor();
                    if (rmbt.rMinor != null) {
                        rMinor = rmbt.rMinor;
                        m = rMinor.getGraph().numberOfEdges();
                        def = n * (n - 1) / 2 - m;
                    }
                }
            }

            Block(final TreeDecomposition td, final int anchor, final XBitSet treeCompo) {
                this.td = td;
                this.treeCompo = treeCompo;
                assert td.g == h;
                component = td.unionBags(treeCompo).subtract(td.bagAt(anchor));
                separator = h.neighborSet(component);
                assert separator.isSubset(td.bagAt(anchor));

                final XBitSet closure = component.unionWith(separator);
                sub = new Subgraph(h, closure);
                final RootedMinorGreedy rmg = new RootedMinorGreedy(sub.h, separator.convert(sub.conv));

                rMinor = rmg.contract();

                final int n = separator.cardinality();
                assert rMinor.m == n;
                final int m = rMinor.getGraph().numberOfEdges();
                def = n * (n - 1) / 2 - m;
            }


            Set<XBitSet> pmcsForComponent() {
                final Set<XBitSet> pmcs = new HashSet<>();
                if (treeCompo == null) {
                    pmcs.add(separator.unionWith(component));
                } else {
                    for (final int b : treeCompo.toArray()) {
                        assert td.bagAt(b).cardinality() <= gLB + 1;
                        pmcs.add(td.bagAt(b));
                    }
                }
                return pmcs;
            }

            void getContractions() {
                contractions = new HashSet<>();
                Minor minor1 = new Minor(h);
                final Iterable<Edge> edges = h.edgeList();
                while (contractions.size() < sub.h.n - rMinor.m) {
                    final XBitSet sep = separator.convert(minor1.map);
                    Minor minor2 = null;
                    for (final Edge e : edges) {
                        final int u = minor1.map[e.u];
                        final int v = minor1.map[e.v];
                        if (u == v) {
                            continue;
                        }
                        if (!(sep.get(u) && component.get(e.v) ||
                                sep.get(v) && component.get(e.u))) {
                            continue;
                        }
                        final int u2 = sub.conv[e.u];
                        final int v2 = sub.conv[e.v];
                        if (rMinor.map[u2] == rMinor.map[v2]) {
                            minor2 = minor1.contract(u, v);
                            contractions.add(e);
                            break;
                        }
                    }
                    assert minor2 != null;
                    minor1 = minor2;
                }
                assert contractions.size() == sub.h.n - rMinor.m;
            }

            @Override
            public String toString() {
                return "block sep " + separator + " comopnent " + component + " def " + def +
                        " contractions " + contractions;
            }

            @Override
            public int compareTo(final Block s) {
                if (def != s.def) {
                    return def - s.def;
                }
                return XBitSet.cardinalityComparator.compare(separator, s.separator);
            }

            @Override
            public boolean equals(Object o) {
                return o instanceof Block && compareTo((Block) o) == 0;
            }
        }
    }
}
