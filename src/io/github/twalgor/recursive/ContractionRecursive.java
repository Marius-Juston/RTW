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

    public ContractionRecursive(Graph g) {
        this.g = g;

        if (0L == ContractionRecursive.t0) {
            t0 = System.currentTimeMillis();
        }
    }


    private static TreeDecomposition greedyDecomposition(Graph h) {
        Graph h1 = h.copy();
        MMAF mmaf = new MMAF(h1);
        mmaf.triangulate();
        TreeDecomposition td = Chordal.chordalToTD(h1);
        td.g = h;
        return td;
    }

    public TreeDecomposition decompose() {
        computeWidth();
        return root.aDecomposition();
    }

    private void computeWidth() {
        NaiveContractionLB nclb = new NaiveContractionLB(g);
        nclb.lowerBound();
        gLB = nclb.lb;
        obs = nclb.obs;


        TreeDecomposition td = greedyDecomposition(g);

        PIDImprover pidimp = new PIDImprover(g, td.setOfBags());
        Value val = pidimp.opt;

        while (true) {
            pidimp.improve(UNIT_BUDGET_UB * 10);
            if (0 <= pidimp.opt.compareTo(val)) {
                break;
            }
            val = pidimp.opt;
        }

        kTarget = val.width - 1;
        PIDIterative pidi = new PIDIterative(g, kTarget);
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

        EdgeValue(Edge edge, Graph h) {
            this.edge = edge;
            this.h = h;
        }

        static int compare(int nMiss1, int deg1, int nMiss2, int deg2) {
            if (nMiss1 * deg2 == nMiss2 * deg1) {
                return deg1 - deg2;
            } else {
                return nMiss1 * deg2 - nMiss2 * deg1;
            }
        }

        static int nMissings(int u, int v, Graph h) {
            int count = 0;
            XBitSet nb = h.neighborSet[u].removeBit(v);
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                count += nb.subtract(h.neighborSet[w]).cardinality() - 1;
            }

            return count / 2;
        }

        void evaluate() {
            int du = h.neighborSet[edge.u].cardinality();
            int dv = h.neighborSet[edge.v].cardinality();
            int mu = nMissings(edge.u, edge.v, h);
            int mv = nMissings(edge.v, edge.u, h);
            if (0 > EdgeValue.compare(mu, du, mv, dv)) {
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
        public int compareTo(EdgeValue ev) {
            int c = compare(nMiss1, deg1, ev.nMiss1, ev.deg1);
            if (0 != c) {
                return c;
            } else {
                return compare(nMiss2, deg2, ev.nMiss2, ev.deg2);
            }
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof EdgeValue && 0 == this.compareTo((EdgeValue) o);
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

        Node(Graph g, PIDIterative pidi) {
            h = g;
            minor = new Minor(g);
            this.pidi = pidi;
            td = pidi.getTD();
            availables = g.edgeList();
            sortAvailables();
            reducerMap = new HashMap<>();
        }

        Node(Node parent, Edge e) {
            this.parent = parent;

            iMinor = new Minor(parent.h);
            iMinor = iMinor.contract(e.u, e.v);
            h = iMinor.getGraph();
            minor = iMinor.composeWith(parent.minor);
            initialBounds();
            inheritAvailables();
        }

        Node(Node parent, Edge e, Node ancestor) {
            this.parent = parent;

            iMinor = new Minor(parent.h);
            iMinor = iMinor.contract(e.u, e.v);
            h = iMinor.getGraph();
            minor = iMinor.composeWith(parent.minor);
            inheritPMCs(ancestor);
        }

        Node(Node parent, Block safeBlock) {
            this.parent = parent;
            iMinor = new Minor(parent.h);
            for (Edge e : safeBlock.contractions) {
                iMinor = iMinor.contract(iMinor.map[e.u], iMinor.map[e.v]);
            }
            h = iMinor.getGraph();
            minor = iMinor.composeWith(parent.minor);
            initialBounds();

            inheritAvailables();
        }

        int ub() {
            if (this == root) {
                return pidi.width();
            }
            if (null != this.pidi && pidi.width() < root.ub()) {
                return pidi.width();
            } else {
                return root.ub();
            }
        }


        void initialBounds() {
            ContractionBT cbt = new ContractionBT(parent.h, iMinor, parent.pidi.pmcs());
            td = cbt.firstTD();
            td = MinimalizeTD.minimalize(td);
            Set<XBitSet> pmcs = td.setOfBags();
            pidi = new PIDIterative(h, kTarget);
            pidi.importPMCs(pmcs);
            ub();
            root.ub();
        }


        void inheritPMCs(Node node) {


            Minor minor1 = minor.rebase(node.minor);
            Set<XBitSet> pmcs1 = node.pidi.pmcs();
            if (pmcs1.size() > h.n * N_CONDUCIVES_RATIO) {
                pmcs1 = node.pidi.conducives(h.n * N_CONDUCIVES_RATIO);
            }
            ContractionBT cbt = new ContractionBT(node.h, minor1, pmcs1);

            Collection<XBitSet> pmcs = new HashSet<>();
            TreeDecomposition td = cbt.firstTD();
            while (null != td) {
                td = MinimalizeTD.minimalize(td);
                pmcs.addAll(td.setOfBags());
                td = cbt.anotherTD();
            }
            if (null == this.pidi) {
                pidi = new PIDIterative(h, kTarget);
            }
            pidi.importPMCs(pmcs);
        }


        void inheritAvailables() {
            reducerMap = new HashMap<>();
            for (Map.Entry<Edge, Node> entry : parent.reducerMap.entrySet()) {
                Edge e = entry.getKey();
                int u = iMinor.map[e.u];
                int v = iMinor.map[e.v];
                Edge e1 = new Edge(u, v, h.n);

                reducerMap.put(e1, entry.getValue());
            }

            Set<Edge> inherited = new HashSet<>();
            for (Edge e : parent.availables) {
                int u = iMinor.map[e.u];
                int v = iMinor.map[e.v];
                if (u != v) {

                    Edge e1 = new Edge(u, v, h.n);
                    if (null == this.reducerMap.get(e1)) {
                        inherited.add(e1);
                    }
                }
            }
            availables = new ArrayList<>(inherited);
            sortAvailables();
        }

        void sortAvailables() {
            Map<Edge, EdgeValue> evalMap = new HashMap<>();
            for (Edge e : availables) {
                EdgeValue ev = new EdgeValue(e, h);
                ev.evaluate();
                evalMap.put(e, ev);
            }
            availables.sort(Comparator.comparing(evalMap::get));
        }

        void importFrom(Node node) {
            Minor minor1 = node.minor.rebase(minor);
            UncontractionBT ubt = new UncontractionBT(h, minor1,
                    node.pidi.conducives(h.n * N_CONDUCIVES_RATIO));
            int oldUB = ub();
            TreeDecomposition td1 = ubt.firstTD();

            if (null == td1) {
                return;
            }
            while (null != td1) {
                Graph cg = h.copy();
                for (XBitSet bag : td1.setOfBags()) {
                    cg.fill(bag);
                }
                SemiPIDConstr spidIncr = new SemiPIDConstr(h, cg);
                spidIncr.decideWidth();
                Set<XBitSet> pmcs = spidIncr.usefulPMCs();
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

            Block safe = findSafeBlock();
            if (null != safe) {
                processSafeSeparator(safe);
                return;
            }

            if (ub() <= kTarget) {
                return;
            }

            for (Map.Entry<Edge, Node> entry : reducerMap.entrySet()) {
                Edge e = entry.getKey();
                if (e.u == e.v) {
                    Node node = entry.getValue();

                    inheritPMCs(node);

                    return;
                }

                Node child = new Node(this, e, entry.getValue());
                importFrom(child);
                if (ub() <= kTarget) {
                    return;
                }
            }

            nChild = 0;
            while (!availables.isEmpty()) {
                Edge e = availables.get(0);
                availables.remove(e);
                child = new Node(this, e);
                child.improveUB();

                if (gLB == root.ub()) {
                    return;
                }
                nChild++;
                reducerMap.put(e, child);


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


        void processSafeSeparator(Block block) {

            child = new Node(this, block);

            block.separator.convert(child.iMinor.map);


            child.improveUB();

            if (child.ub() == root.ub()) {

                return;
            }

            Set<XBitSet> pmcs = importPMCsViaSafeSep(child, block);
            pidi = new PIDIterative(h, kTarget);
            pidi.importPMCs(pmcs);

        }


        Block findSafeBlock() {
            for (int v = 0; v < h.n; v++) {
                Block block = blockOn(v);
                if (null == block) {
                    continue;
                }
                if (block.separator.cardinality() +
                        block.component.cardinality() <= gLB + 1 &&
                        0 == block.def) {
                    block.getContractions();
                    return block;
                }
            }

            Graph treeOfTD = td.toTree();
            XBitSet treeNodes = treeOfTD.all.removeBit(0);
            XBitSet largeNodes = new XBitSet();
            for (int b : treeNodes.toArray()) {
                if (td.bagAt(b).cardinality() > gLB) {
                    largeNodes.set(b);
                }
            }
            XBitSet smalls = treeNodes.subtract(largeNodes);
            for (int b : smalls.toArray()) {
                Iterable<XBitSet> subtrees = treeOfTD.componentsOf(treeNodes.removeBit(b));
                for (XBitSet subtree : subtrees) {
                    if (!subtree.intersects(largeNodes)) {
                        Block block = new Block(td, b, subtree);
                        if (0 == block.def) {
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

        Block blockOn(int v) {
            XBitSet sep = h.neighborSet[v];
            Iterable<XBitSet> components = h.separatedComponents(sep.addBit(v));
            for (XBitSet compo : components) {
                XBitSet sep1 = h.neighborSet(compo);
                if (sep1.equals(sep)) {
                    return new Block(sep, new XBitSet(new int[]{v}));
                }
                Iterable<XBitSet> fulls = h.fullComponents(sep1);
                for (XBitSet full : fulls) {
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

        Set<XBitSet> importPMCsViaSafeSep(Node child, Block block) {
            int[] map = inversionMap(child.iMinor, h.all.subtract(block.component));
            Set<XBitSet> imported = new HashSet<>();
            for (XBitSet pmc : child.pidi.pmcs()) {


                imported.add(pmc.convert(map));
            }
            Set<XBitSet> fromBlock = block.pmcsForComponent();

            imported.addAll(fromBlock);
            return imported;
        }

        int[] inversionMap(Minor iMinor, XBitSet scope) {
            int[] map = new int[iMinor.m];
            Arrays.fill(map, -1);
            for (int v = 0; v < iMinor.m; v++) {
                XBitSet compo = iMinor.components[v];
                for (int w = scope.nextSetBit(0); 0 <= w; w = scope.nextSetBit(w + 1)) {
                    if (compo.get(w)) {
                        map[v] = w;
                        break;
                    }
                }

            }
            return map;
        }


        @Override
        public String toString() {
            StringBuilder sb = new StringBuilder();
            sb.append("Node n ").append(h.n).append(" nChild ").append(nChild).append(" gLB ").append(gLB).append(", ub ").append(ub()).append(" kTarget ").append(kTarget);
            sb.append(" pmcs ").append(pidi.pmcMap.size());
            if (null != this.availables) {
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

            Block(XBitSet separator, XBitSet component) {
                this.separator = separator;
                this.component = component;
                XBitSet closure = component.unionWith(separator);
                sub = new Subgraph(h, closure);
                RootedMinorGreedy rmg = new RootedMinorGreedy(sub.h, separator.convert(sub.conv));

                rMinor = rmg.contract();

                int n = separator.cardinality();

                int m = rMinor.getGraph().numberOfEdges();
                def = n * (n - 1) / 2 - m;
                if (0 < this.def && 2 >= this.def) {
                    RootedMinorBoundedDepthBacktrack rmbt =
                            new RootedMinorBoundedDepthBacktrack(sub.h, separator.convert(sub.conv));
                    rmbt.hasCliqueMinor();
                    if (null != rmbt.rMinor) {
                        rMinor = rmbt.rMinor;
                        m = rMinor.getGraph().numberOfEdges();
                        def = n * (n - 1) / 2 - m;
                    }
                }
            }

            Block(TreeDecomposition td, int anchor, XBitSet treeCompo) {
                this.td = td;
                this.treeCompo = treeCompo;

                component = td.unionBags(treeCompo).subtract(td.bagAt(anchor));
                separator = h.neighborSet(component);


                XBitSet closure = component.unionWith(separator);
                sub = new Subgraph(h, closure);
                RootedMinorGreedy rmg = new RootedMinorGreedy(sub.h, separator.convert(sub.conv));

                rMinor = rmg.contract();

                int n = separator.cardinality();

                int m = rMinor.getGraph().numberOfEdges();
                def = n * (n - 1) / 2 - m;
            }


            Set<XBitSet> pmcsForComponent() {
                Set<XBitSet> pmcs = new HashSet<>();
                if (null == this.treeCompo) {
                    pmcs.add(separator.unionWith(component));
                } else {
                    for (int b : treeCompo.toArray()) {

                        pmcs.add(td.bagAt(b));
                    }
                }
                return pmcs;
            }

            void getContractions() {
                contractions = new HashSet<>();
                Minor minor1 = new Minor(h);
                Iterable<Edge> edges = h.edgeList();
                while (contractions.size() < sub.h.n - rMinor.m) {
                    XBitSet sep = separator.convert(minor1.map);
                    Minor minor2 = null;
                    for (Edge e : edges) {
                        int u = minor1.map[e.u];
                        int v = minor1.map[e.v];
                        if (u == v) {
                            continue;
                        }
                        if (!(sep.get(u) && component.get(e.v) ||
                                sep.get(v) && component.get(e.u))) {
                            continue;
                        }
                        int u2 = sub.conv[e.u];
                        int v2 = sub.conv[e.v];
                        if (rMinor.map[u2] == rMinor.map[v2]) {
                            minor2 = minor1.contract(u, v);
                            contractions.add(e);
                            break;
                        }
                    }

                    minor1 = minor2;
                }

            }

            @Override
            public String toString() {
                return "block sep " + separator + " comopnent " + component + " def " + def +
                        " contractions " + contractions;
            }

            @Override
            public int compareTo(Block s) {
                if (def != s.def) {
                    return def - s.def;
                }
                return XBitSet.cardinalityComparator.compare(separator, s.separator);
            }

            @Override
            public boolean equals(Object o) {
                return o instanceof Block && 0 == this.compareTo((Block) o);
            }
        }
    }
}
