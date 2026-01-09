package io.github.twalgor.improver;

import io.github.twalgor.common.*;
import io.github.twalgor.decomposer.SemiPID;
import io.github.twalgor.sieve.SubblockSieve;

import java.util.*;


public class PIDIterative {
    private static final boolean VERIFY = true;

    private static final boolean FINISH_BY_SEMIPID = true;
    private final int k;
    private final Graph g;
    public Map<XBitSet, PMC> pmcMap;
    private int nTicks;
    private int budget;
    private Map<XBitSet, Block> blockMap;
    private SubblockSieve[] feasiblesSieve;
    private Queue<Block> queue;
    private Set<XBitSet> feasibles;
    private Block whole;
    private int nsf;

    public PIDIterative(Graph g, int k) {
        this.g = g;
        this.k = k;

        blockMap = new HashMap<>();
        pmcMap = new HashMap<>();
        queue = new PriorityQueue<>();
        whole = makeBlock(g.all);

    }

    private static TreeDecomposition greedyDecomposition(Graph h) {
        return PIDImprover.greedyDecomposition(h);
    }

    private static boolean isSmall(XBitSet compo, XBitSet sep, Graph g) {
        return (compo.cardinality() << 1) + sep.cardinality() <= g.n;
    }

    public void importPMCs(Iterable<? extends XBitSet> pmcs) {
        for (XBitSet pmc : pmcs) {
            makePMC(pmc);
        }
        btDP();
    }

    public int width() {
        return whole.width;
    }

    public Set<XBitSet> pmcs() {
        Set<XBitSet> pmcs = new HashSet<>();
        for (PMC p : pmcMap.values()) {
            pmcs.add(p.separator);
        }
        return pmcs;
    }

    private void basePMCs() {
        for (int v = 0; v < g.n; v++) {
            if (g.neighborSet[v].cardinality() > k) {
                continue;
            }
            XBitSet closure = g.neighborSet[v].addBit(v);
            XBitSet rest = g.all.subtract(closure);
            XBitSet core = closure.subtract(g.neighborSet(rest));
            if (g.isClique(core) && core.nextSetBit(0) == v &&
                    g.isCliquish(closure)) {
                makePMC(closure);
            }
        }
    }

    private void btDP() {
        for (PMC p : pmcMap.values()) {
            p.registerAsCap();
        }

        Block[] ba = blockMap.values().toArray(new Block[0]);

        Arrays.sort(ba, (b1, b2) -> XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));

        for (Block block : ba) {
            if (block.isSmall()) {
                block.evaluate();
            }
        }
        whole.evaluate();
    }

    public void improve(int budget) {
        if (whole.width <= k) {
            return;
        }

        this.budget = budget;

        nTicks = 0;

        feasiblesSieve = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            feasiblesSieve[v] = new SubblockSieve(g, k + 1);
        }
        for (Block block : blockMap.values()) {
            block.sieved = false;
        }

        collectFeasibles();

        nsf = feasibles.size();
        XBitSet[] fa = feasibles.toArray(new XBitSet[0]);
        Arrays.sort(fa);

        queue.clear();
        for (Block block : blockMap.values()) {
            block.queued = false;
        }

        for (XBitSet feasible : fa) {
            Block block = makeBlock(feasible);
            block.enter();
        }

        loop();

    }

    private void loop() {
        while (!queue.isEmpty()) {
            Block block = queue.remove();
            if (block.equals(whole)) {
                break;
            }
            block.search();
            if (feasibles.contains(g.all)) {
                break;
            }
            if (queue.isEmpty()) {
                collectFeasibles();
                int nsf1 = feasibles.size();
                if (nsf1 == nsf) {
                    break;
                } else {
                    nsf = nsf1;
                    XBitSet[] fa = feasibles.toArray(new XBitSet[0]);
                    Arrays.sort(fa);

                    for (Block b : blockMap.values()) {
                        b.queued = false;
                    }
                    for (XBitSet feasible : fa) {
                        Block b = makeBlock(feasible);
                        b.enter();
                    }
                }
            }
            if (nTicks > budget) {
                return;
            }
        }
        btDP();
    }

    private void collectFeasibles() {
        feasibles = new HashSet<>();
        for (Block block : blockMap.values()) {
            if (0 < block.width && block.width <= k) {
                feasibles.add(block.vertices);
            }
        }
    }

    public void finish() {
        if (FINISH_BY_SEMIPID) {
            finishBySemiPID();
            return;
        }

        basePMCs();
        btDP();
        collectFeasibles();
        XBitSet[] fa = feasibles.toArray(new XBitSet[0]);
        Arrays.sort(fa);

        queue = new PriorityQueue<>((b1, b2) ->
                XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));

        for (Block block : blockMap.values()) {
            block.queued = false;
        }

        for (XBitSet feasible : fa) {
            Block block = makeBlock(feasible);
            block.enter();
        }

        while (!queue.isEmpty()) {
            Block block = queue.remove();
            if (block.equals(whole)) {
                return;
            }
            block.search();
        }
        if (VERIFY) {
            long t0 = System.currentTimeMillis();
            verify();
            System.out.println("verify took " + (System.currentTimeMillis() - t0) + " millisecs");
        }
    }

    private void finishBySemiPID() {
        SemiPID spid = new SemiPID(g, k, false);
        if (spid.isFeasible()) {
//      Set<XBitSet> pmcs = spid.conducives(N_CONDUCIVES);
            TreeDecomposition td = spid.getTD();
            td = MinimalizeTD.minimalize(td);
            Set<XBitSet> pmcs = td.setOfBags();
            blockMap = new HashMap<>();
            pmcMap = new HashMap<>();
            queue = new PriorityQueue<>();
            whole = makeBlock(g.all);
            importPMCs(pmcs);
            btDP();

        }
    }

    private void verify() {
        SemiPID spid = new SemiPID(g, k, false);
        boolean f = spid.isFeasible();
        if (f) {
            TreeDecomposition td = spid.getTD();
            System.out.println("k " + k + " width " + td.width + " feasible " + true + " whole.width " + whole.width);
            System.out.println("feasibles.contains(g.all) " + feasibles.contains(g.all));
            td.validate();
            td = MinimalizeTD.minimalize(td);
            Map<XBitSet, XBitSet> sFeasiblesMap = new HashMap<>();
            for (XBitSet bag : td.setOfBags()) {
                PMC p = new PMC(bag);
                XBitSet feasible = p.toCap.vertices;
                sFeasiblesMap.put(feasible, bag);
                System.out.println("feasible " + feasible + " nb " +
                        g.neighborSet(feasible) + " cap " + bag);
            }

            XBitSet[] sfa = sFeasiblesMap.keySet().toArray(new XBitSet[0]);
            Arrays.sort(sfa, XBitSet.cardinalityComparator);
            for (XBitSet feasible : sfa) {
                XBitSet sep = g.neighborSet(feasible);
                if (!isSmall(feasible, sep, g) && !feasible.equals(g.all)) {
                    continue;
                }
                if (!feasibles.contains(feasible)) {
                    System.out.println("feasible missing " + feasible + " sep " + sep);
                    XBitSet pmc = sFeasiblesMap.get(feasible);
                    PMC p = pmcMap.get(pmc);
                    if (null == p) {
                        System.out.println("pmc " + pmc + " not present");
                        p = makePMC(pmc);
                    } else {
                        System.out.println("pmc " + pmc + " present");
                    }
                    System.out.println("toCap " + p.toCap);
                    System.out.println("iBlocks:");
                    for (Block block : p.iBlocks) {
                        System.out.println("  " + block);
                        System.out.println("  " + feasibles.contains(block.vertices) + " " + sFeasiblesMap.get(block.vertices));
                    }
                    Iterable<XBitSet> components = g.separatedComponents(pmc);
                    System.out.println("components:");
                    for (XBitSet compo : components) {
                        System.out.println("  " + compo + " " +
                                g.neighborSet(compo) + " " + pmc.subtract(g.neighborSet(compo)));
                    }
                }
            }
            throw new RuntimeException("wrong infeasibility " + k);
        }
    }

    public TreeDecomposition getTD() {
        TreeDecomposition td = new TreeDecomposition(0, 0, g);
        whole.fillTD(td);
        return td;
    }


    public Set<XBitSet> conducives(int nConducives) {
        Set<XBitSet> result = new HashSet<>();
        for (PMC pmc : pmcMap.values()) {
            if (result.contains(pmc.separator)) {
                continue;
            }
            if (pmc.toCap.equals(whole) &&
                    pmc.width() == whole.width) {
                pmc.collectConducives(result);
            }
            if (result.size() > nConducives) {
                return result;
            }
        }
        return result;
    }

    private boolean isSmall2(XBitSet compo, XBitSet sep) {
        return (compo.cardinality() << 1) + sep.cardinality() <= g.n;
    }

    private PMC makePMC(XBitSet separator) {
        PMC p = pmcMap.get(separator);
        if (null == p) {
            p = new PMC(separator);
            pmcMap.put(separator, p);
        }
        return p;
    }

    private Block makeBlock(XBitSet component) {
        Block f = blockMap.get(component);
        if (null == f) {
            f = new Block(component);
            blockMap.put(component, f);
        }
        return f;
    }

    class Block implements Comparable<Block> {

        final XBitSet vertices;
        final XBitSet separator;
        int width;
        Set<PMC> caps;
        boolean queued;
        boolean sieved;
        int trial;

        Block(XBitSet vertices) {
            this(vertices, g.neighborSet(vertices));
        }

        Block(XBitSet vertices, XBitSet separator) {
            this.vertices = vertices;
            this.separator = separator;
            width = vertices.cardinality() + separator.cardinality() - 1;
        }

        void evaluate() {
            if (null != this.caps) {
                for (PMC cap : caps) {

                    cap.evaluate();
                }
            }
        }

        void enter() {
            if (!sieved) {
                sieved = true;
                int v0 = vertices.nextSetBit(0);
                feasibles.add(vertices);
                feasiblesSieve[v0].add(vertices, separator);
            }
            if (!queued) {
                queued = true;
                queue.add(this);
            }
        }

        void search() {


            trial++;
            Iterable<XBitSet> fulls = g.fullComponents(separator);
            XBitSet largeFull = null;
            for (XBitSet full : fulls) {
                if (!isSmall2(full, g.neighborSet(full))) {

                    largeFull = full;
                }
            }
            if (null != largeFull) {
                search(largeFull, separator, 0);
            } else {
                for (XBitSet full : fulls) {
                    if (full.equals(vertices)) {
                        continue;
                    }
                    search(full, separator, 0);
                }
            }
        }

        void search(XBitSet scope, XBitSet sep, int vMin) {
            nTicks++;


            if (sep.cardinality() <= k + 1) {
                for (int w : sep.toArray()) {
                    XBitSet nb = scope.intersectWith(g.neighborSet[w]);
                    XBitSet union = sep.unionWith(nb);


                    if (g.isPMC(union)) {
                        PMC p = makePMC(union);
                        p.evaluate();
                        if (p.toCap.width <= k) {
                            p.toCap.enter();
                        }
                    }
                }
            }

            for (int v0 = scope.nextSetBit(vMin); 0 <= v0; v0 = scope.nextSetBit(v0 + 1)) {
                ArrayList<XBitSet> candidates = feasiblesSieve[v0].get(scope, sep);
                for (XBitSet cand : candidates) {

                    XBitSet candSep = g.neighborSet(cand);
                    XBitSet rest = scope.subtract(cand).subtract(candSep);
                    XBitSet unionSep = sep.unionWith(candSep);

                    tryUnion(rest, unionSep, v0);
                }
            }


        }

        void tryUnion(XBitSet rest, XBitSet unionSep, int vMin) {
            Iterable<XBitSet> components = g.componentsOf(rest);
            Collection<XBitSet> fulls = new ArrayList<>();
            XBitSet largeFull = null;
            for (XBitSet compo : components) {
                if (g.neighborSet(compo).equals(unionSep)) {
                    fulls.add(compo);
                    if (!isSmall2(compo, g.neighborSet(compo))) {
                        largeFull = compo;
                    }
                }
            }

            if (fulls.isEmpty()) {
                if (g.isPMC(unionSep)) {
                    PMC p = makePMC(unionSep);
                    for (Block block : p.iBlocks) {
                        if (!feasibles.contains(block.vertices)) {
                            LocalGraph local = block.localGraph();
                            TreeDecomposition td = greedyDecomposition(local.h);
                            if (td.width <= k) {
                                List<Block> blockList = new ArrayList<>();
                                for (XBitSet bag : td.setOfBags()) {
                                    XBitSet pmc = bag.convert(local.inv);

                                    PMC p1 = makePMC(pmc);
                                    blockList.add(p1.toCap);
                                }
                                blockList.sort((b1, b2) ->
                                        XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));
                                for (Block b : blockList) {
                                    b.evaluate();

                                    b.enter();
                                }
                            }
                        }
                    }
                    p.evaluate();
                    if (p.toCap.width <= k) {
                        p.toCap.enter();
                    }
                }
                return;
            }
            if (unionSep.cardinality() == k + 1) {
                return;
            }

            for (XBitSet full : fulls) {
                if (null == largeFull || full == largeFull)
                    search(full, unionSep, vMin + 1);
            }
        }

        LocalGraph localGraph() {
            return new LocalGraph(g, vertices.unionWith(separator));
        }

        void addCap(PMC cap) {
            if (null == this.caps) {
                caps = new HashSet<>();
            }
            caps.add(cap);
        }

        int fillTD(TreeDecomposition td) {
            PMC cap = bestCap();
            if (null == cap) {
                LocalGraph local = localGraph();
                TreeDecomposition td1 = greedyDecomposition(local.h);
                int r = findBagContaining(td1, separator.convert(local.conv));
                return fillTDFromTD(td1, r, 0, local.inv, td);
            }

            int b = td.addBag(cap.separator.toArray());
            for (Block f : cap.iBlocks) {
                if (f.vertices.isSubset(vertices)) {
                    int b1 = f.fillTD(td);
                    td.addEdge(b, b1);
                }
            }
            return b;
        }

        int fillTDFromTD(TreeDecomposition fromTD, int fromB, int p, int[] conv, TreeDecomposition td) {
            int b = td.addBag(fromTD.bagAt(fromB).convert(conv).toArray());
            for (int fromB1 : fromTD.neighbor[fromB]) {
                if (fromB1 == p) {
                    continue;
                }
                int b1 = fillTDFromTD(fromTD, fromB1, fromB, conv, td);
                td.addEdge(b, b1);
            }
            return b;
        }

        int findBagContaining(TreeDecomposition td, XBitSet vs) {
            for (int b = 1; b <= td.nb; b++) {
                if (vs.isSubset(td.bagAt(b))) {
                    return b;
                }
            }
            return -1;
        }

        PMC bestCap() {
            if (null == this.caps) {
                return null;
            }
            PMC best = null;
            int width = 0;
            for (PMC cap : caps) {
                int w = cap.width();
                if (null == best || w < width) {
                    best = cap;
                    width = w;
                }
            }
            return best;
        }

        @Override
        public int hashCode() {
            return vertices.hashCode();
        }

        @Override
        public boolean equals(Object x) {
            Block f = (Block) x;
            return vertices.equals(f.vertices);
        }

        @Override
        public int compareTo(Block f) {
            if (trial != f.trial) {
                return trial - f.trial;
            }
            return -XBitSet.cardinalityComparator.compare(vertices, f.vertices);
        }

        @Override
        public String toString() {
            StringBuilder sb = new StringBuilder();
            sb.append("Block: separator ").append(separator).append(" vertices ").append(vertices).append(" width ").append(width).append(" sieved ").append(sieved).append(" queued ").append(queued);
            if (null != this.caps) {
                sb.append(" caps ").append(caps.size());
            }
            return sb.toString();
        }


        boolean isSmall() {
            return isSmall2(vertices, separator);
        }
    }

    class PMC {
        XBitSet separator;
        Block[] iBlocks;
        Block toCap;

        PMC(XBitSet separator) {

            this.separator = separator;
            ArrayList<XBitSet> components = g.separatedComponents(separator);
            components.sort((c1, c2) -> -XBitSet.cardinalityComparator.compare(c1, c2));
            iBlocks = new Block[components.size()];
            for (int i = 0; i < iBlocks.length; i++) {
                iBlocks[i] = makeBlock(components.get(i));
            }

            XBitSet inner = smallInner();
            if (null == inner) {
                toCap = makeBlock(g.all);
            } else {
                toCap = makeBlock(inner);
                ArrayList<Block> iBlockList = new ArrayList<>();
                for (Block block : iBlocks) {
                    if (block.vertices.isSubset(inner)) {
                        iBlockList.add(block);
                    }
                }
                iBlocks = iBlockList.toArray(new Block[0]);
            }

            toCap.addCap(this);
        }

        XBitSet smallInner() {
            Set<XBitSet> seps = new HashSet<>();
            for (Block iBlock : iBlocks) {
                seps.add(iBlock.separator);
            }
            XBitSet[] sa = seps.toArray(new XBitSet[0]);
            Arrays.sort(sa, (s1, s2) -> -XBitSet.cardinalityComparator.compare(s1, s2));
            for (XBitSet sep : sa) {
                XBitSet inner = innerOf(sep);
                if (null != inner) {
                    return inner;
                }
            }
            return null;
        }

        XBitSet innerOf(XBitSet sep) {
            Iterable<XBitSet> fulls = g.fullComponents(sep);
            XBitSet largest = null;
            XBitSet inner = null;
            for (XBitSet full : fulls) {
                if (full.intersects(separator)) {
                    inner = full;
                }
                if (null == largest || 0 < XBitSet.cardinalityComparator.compare(full, largest)) {
                    largest = full;
                }
            }
            if (isSmall2(inner, sep) && inner != largest) {
                return inner;
            } else {
                return null;
            }
        }

        void evaluate() {
            int w = width();
            if (w < toCap.width) {
                toCap.width = w;
            }
        }

        int width() {
            int width = separator.cardinality() - 1;
            for (Block block : iBlocks) {

                if (block.width > width) {
                    width = block.width;
                }
            }
            if (width < toCap.width) {
                toCap.width = width;
            }
            return width;
        }

        void collectConducives(Set<XBitSet> result) {
            if (result.contains(separator)) {
                return;
            }
            result.add(separator);
            for (Block f : iBlocks) {
                PMC cap = f.bestCap();
                if (null != cap) {
                    f.bestCap().collectConducives(result);
                } else {
                    LocalGraph local = f.localGraph();
                    TreeDecomposition td = greedyDecomposition(local.h);
                    result.addAll(XBitSet.convertAll(td.setOfBags(), local.inv));
                }
            }
        }

        void registerAsCap() {
            toCap.addCap(this);
        }

        @Override
        public String toString() {
            return "pmc " + separator + " " + iBlocks.length + " blocks";
        }
    }

}
