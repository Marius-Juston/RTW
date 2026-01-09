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

    public PIDIterative(final Graph g, final int k) {
        this.g = g;
        this.k = k;

        blockMap = new HashMap<>();
        pmcMap = new HashMap<>();
        queue = new PriorityQueue<>();
        whole = makeBlock(g.all);

    }

    private static TreeDecomposition greedyDecomposition(final Graph h) {
        return PIDImprover.greedyDecomposition(h);
    }

    private static boolean isSmall(final XBitSet compo, final XBitSet sep, final Graph g) {
        return (compo.cardinality() << 1) + sep.cardinality() <= g.n;
    }

    public void importPMCs(final Iterable<? extends XBitSet> pmcs) {
        for (final XBitSet pmc : pmcs) {
            makePMC(pmc);
        }
        btDP();
    }

    public int width() {
        return whole.width;
    }

    public Set<XBitSet> pmcs() {
        final Set<XBitSet> pmcs = new HashSet<>();
        for (final PMC p : pmcMap.values()) {
            pmcs.add(p.separator);
        }
        return pmcs;
    }

    private void basePMCs() {
        for (int v = 0; v < g.n; v++) {
            if (g.neighborSet[v].cardinality() > k) {
                continue;
            }
            final XBitSet closure = g.neighborSet[v].addBit(v);
            final XBitSet rest = g.all.subtract(closure);
            final XBitSet core = closure.subtract(g.neighborSet(rest));
            if (g.isClique(core) && core.nextSetBit(0) == v &&
                    g.isCliquish(closure)) {
                makePMC(closure);
            }
        }
    }

    private void btDP() {
        for (final PMC p : pmcMap.values()) {
            p.registerAsCap();
        }

        final Block[] ba = blockMap.values().toArray(new Block[0]);

        Arrays.sort(ba, (b1, b2) -> XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));

        for (final Block block : ba) {
            if (block.isSmall()) {
                block.evaluate();
            }
        }
        whole.evaluate();
    }

    public void improve(final int budget) {
        if (whole.width <= k) {
            return;
        }

        this.budget = budget;

        nTicks = 0;

        feasiblesSieve = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            feasiblesSieve[v] = new SubblockSieve(g, k + 1);
        }
        for (final Block block : blockMap.values()) {
            block.sieved = false;
        }

        collectFeasibles();

        nsf = feasibles.size();
        final XBitSet[] fa = feasibles.toArray(new XBitSet[0]);
        Arrays.sort(fa);

        queue.clear();
        for (final Block block : blockMap.values()) {
            block.queued = false;
        }

        for (final XBitSet feasible : fa) {
            final Block block = makeBlock(feasible);
            block.enter();
        }

        loop();

    }

    private void loop() {
        while (!queue.isEmpty()) {
            final Block block = queue.remove();
            if (block.equals(whole)) {
                break;
            }
            block.search();
            if (feasibles.contains(g.all)) {
                break;
            }
            if (queue.isEmpty()) {
                collectFeasibles();
                final int nsf1 = feasibles.size();
                if (nsf1 == nsf) {
                    break;
                } else {
                    nsf = nsf1;
                    final XBitSet[] fa = feasibles.toArray(new XBitSet[0]);
                    Arrays.sort(fa);

                    for (final Block b : blockMap.values()) {
                        b.queued = false;
                    }
                    for (final XBitSet feasible : fa) {
                        final Block b = makeBlock(feasible);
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
        for (final Block block : blockMap.values()) {
            if (block.width > 0 && block.width <= k) {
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
        final XBitSet[] fa = feasibles.toArray(new XBitSet[0]);
        Arrays.sort(fa);

        queue = new PriorityQueue<>((b1, b2) ->
                XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));

        for (final Block block : blockMap.values()) {
            block.queued = false;
        }

        for (final XBitSet feasible : fa) {
            final Block block = makeBlock(feasible);
            block.enter();
        }

        while (!queue.isEmpty()) {
            final Block block = queue.remove();
            if (block.equals(whole)) {
                return;
            }
            block.search();
        }
        if (VERIFY) {
            final long t0 = System.currentTimeMillis();
            verify();
            System.out.println("verify took " + (System.currentTimeMillis() - t0) + " millisecs");
        }
    }

    private void finishBySemiPID() {
        final SemiPID spid = new SemiPID(g, k, false);
        if (spid.isFeasible()) {
//      Set<XBitSet> pmcs = spid.conducives(N_CONDUCIVES);
            TreeDecomposition td = spid.getTD();
            td = MinimalizeTD.minimalize(td);
            final Set<XBitSet> pmcs = td.setOfBags();
            blockMap = new HashMap<>();
            pmcMap = new HashMap<>();
            queue = new PriorityQueue<>();
            whole = makeBlock(g.all);
            importPMCs(pmcs);
            btDP();
            assert whole.width <= k;
        } else {
            assert whole.width > k;
        }
    }

    private void verify() {
        final SemiPID spid = new SemiPID(g, k, false);
        final boolean f = spid.isFeasible();
        if (f) {
            TreeDecomposition td = spid.getTD();
            System.out.println("k " + k + " width " + td.width + " feasible " + true + " whole.width " + whole.width);
            System.out.println("feasibles.contains(g.all) " + feasibles.contains(g.all));
            td.validate();
            td = MinimalizeTD.minimalize(td);
            final Map<XBitSet, XBitSet> sFeasiblesMap = new HashMap<>();
            for (final XBitSet bag : td.setOfBags()) {
                final PMC p = new PMC(bag);
                final XBitSet feasible = p.toCap.vertices;
                sFeasiblesMap.put(feasible, bag);
                System.out.println("feasible " + feasible + " nb " +
                        g.neighborSet(feasible) + " cap " + bag);
            }

            final XBitSet[] sfa = sFeasiblesMap.keySet().toArray(new XBitSet[0]);
            Arrays.sort(sfa, XBitSet.cardinalityComparator);
            for (final XBitSet feasible : sfa) {
                final XBitSet sep = g.neighborSet(feasible);
                if (!isSmall(feasible, sep, g) && !feasible.equals(g.all)) {
                    continue;
                }
                if (!feasibles.contains(feasible)) {
                    System.out.println("feasible missing " + feasible + " sep " + sep);
                    final XBitSet pmc = sFeasiblesMap.get(feasible);
                    PMC p = pmcMap.get(pmc);
                    if (p == null) {
                        System.out.println("pmc " + pmc + " not present");
                        p = makePMC(pmc);
                    } else {
                        System.out.println("pmc " + pmc + " present");
                    }
                    System.out.println("toCap " + p.toCap);
                    System.out.println("iBlocks:");
                    for (final Block block : p.iBlocks) {
                        System.out.println("  " + block);
                        System.out.println("  " + feasibles.contains(block.vertices) + " " + sFeasiblesMap.get(block.vertices));
                    }
                    final Iterable<XBitSet> components = g.separatedComponents(pmc);
                    System.out.println("components:");
                    for (final XBitSet compo : components) {
                        System.out.println("  " + compo + " " +
                                g.neighborSet(compo) + " " + pmc.subtract(g.neighborSet(compo)));
                    }
                }
            }
            throw new RuntimeException("wrong infeasibility " + k);
        }
    }

    public TreeDecomposition getTD() {
        final TreeDecomposition td = new TreeDecomposition(0, 0, g);
        whole.fillTD(td);
        return td;
    }


    public Set<XBitSet> conducives(final int nConducives) {
        final Set<XBitSet> result = new HashSet<>();
        for (final PMC pmc : pmcMap.values()) {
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

    private boolean isSmall2(final XBitSet compo, final XBitSet sep) {
        return (compo.cardinality() << 1) + sep.cardinality() <= g.n;
    }

    private PMC makePMC(final XBitSet separator) {
        PMC p = pmcMap.get(separator);
        if (p == null) {
            p = new PMC(separator);
            pmcMap.put(separator, p);
        }
        return p;
    }

    private Block makeBlock(final XBitSet component) {
        Block f = blockMap.get(component);
        if (f == null) {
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

        Block(final XBitSet vertices) {
            this(vertices, g.neighborSet(vertices));
        }

        Block(final XBitSet vertices, final XBitSet separator) {
            this.vertices = vertices;
            this.separator = separator;
            width = vertices.cardinality() + separator.cardinality() - 1;
        }

        void evaluate() {
            if (caps != null) {
                for (final PMC cap : caps) {
                    assert cap.toCap.equals(this);
                    cap.evaluate();
                }
            }
        }

        void enter() {
            if (!sieved) {
                sieved = true;
                final int v0 = vertices.nextSetBit(0);
                feasibles.add(vertices);
                feasiblesSieve[v0].add(vertices, separator);
            }
            if (!queued) {
                queued = true;
                queue.add(this);
            }
        }

        void search() {
            assert isSmall();

            trial++;
            final Iterable<XBitSet> fulls = g.fullComponents(separator);
            XBitSet largeFull = null;
            for (final XBitSet full : fulls) {
                if (!isSmall2(full, g.neighborSet(full))) {
                    assert !full.equals(vertices);
                    largeFull = full;
                }
            }
            if (largeFull != null) {
                search(largeFull, separator, 0);
            } else {
                for (final XBitSet full : fulls) {
                    if (full.equals(vertices)) {
                        continue;
                    }
                    search(full, separator, 0);
                }
            }
        }

        void search(final XBitSet scope, final XBitSet sep, final int vMin) {
            nTicks++;
            assert sep.cardinality() <= k + 1;

            if (sep.cardinality() <= k + 1) {
                for (final int w : sep.toArray()) {
                    final XBitSet nb = scope.intersectWith(g.neighborSet[w]);
                    final XBitSet union = sep.unionWith(nb);


                    if (g.isPMC(union)) {
                        final PMC p = makePMC(union);
                        p.evaluate();
                        if (p.toCap.width <= k) {
                            p.toCap.enter();
                        }
                    }
                }
            }

            for (int v0 = scope.nextSetBit(vMin); v0 >= 0; v0 = scope.nextSetBit(v0 + 1)) {
                final ArrayList<XBitSet> candidates = feasiblesSieve[v0].get(scope, sep);
                for (final XBitSet cand : candidates) {
                    assert cand.isSubset(scope);
                    final XBitSet candSep = g.neighborSet(cand);
                    final XBitSet rest = scope.subtract(cand).subtract(candSep);
                    final XBitSet unionSep = sep.unionWith(candSep);
                    assert unionSep.cardinality() <= k + 1;
                    tryUnion(rest, unionSep, v0);
                }
            }


        }

        void tryUnion(final XBitSet rest, final XBitSet unionSep, final int vMin) {
            final Iterable<XBitSet> components = g.componentsOf(rest);
            final Collection<XBitSet> fulls = new ArrayList<>();
            XBitSet largeFull = null;
            for (final XBitSet compo : components) {
                if (g.neighborSet(compo).equals(unionSep)) {
                    fulls.add(compo);
                    if (!isSmall2(compo, g.neighborSet(compo))) {
                        largeFull = compo;
                    }
                }
            }

            if (fulls.isEmpty()) {
                if (g.isPMC(unionSep)) {
                    final PMC p = makePMC(unionSep);
                    for (final Block block : p.iBlocks) {
                        if (!feasibles.contains(block.vertices)) {
                            final LocalGraph local = block.localGraph();
                            final TreeDecomposition td = greedyDecomposition(local.h);
                            if (td.width <= k) {
                                final List<Block> blockList = new ArrayList<>();
                                for (final XBitSet bag : td.setOfBags()) {
                                    final XBitSet pmc = bag.convert(local.inv);
                                    assert g.isPMC(pmc);
                                    final PMC p1 = makePMC(pmc);
                                    blockList.add(p1.toCap);
                                }
                                blockList.sort((b1, b2) ->
                                        XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));
                                for (final Block b : blockList) {
                                    b.evaluate();
                                    assert b.width <= k;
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

            for (final XBitSet full : fulls) {
                if (largeFull == null || full == largeFull)
                    search(full, unionSep, vMin + 1);
            }
        }

        LocalGraph localGraph() {
            return new LocalGraph(g, vertices.unionWith(separator));
        }

        void addCap(final PMC cap) {
            if (caps == null) {
                caps = new HashSet<>();
            }
            caps.add(cap);
        }

        int fillTD(final TreeDecomposition td) {
            final PMC cap = bestCap();
            if (cap == null) {
                final LocalGraph local = localGraph();
                final TreeDecomposition td1 = greedyDecomposition(local.h);
                final int r = findBagContaining(td1, separator.convert(local.conv));
                return fillTDFromTD(td1, r, 0, local.inv, td);
            }
            assert cap.width() <= whole.width : cap.width() + " : " + whole.width;
            final int b = td.addBag(cap.separator.toArray());
            for (final Block f : cap.iBlocks) {
                if (f.vertices.isSubset(vertices)) {
                    final int b1 = f.fillTD(td);
                    td.addEdge(b, b1);
                }
            }
            return b;
        }

        int fillTDFromTD(final TreeDecomposition fromTD, final int fromB, final int p, final int[] conv, final TreeDecomposition td) {
            final int b = td.addBag(fromTD.bagAt(fromB).convert(conv).toArray());
            for (final int fromB1 : fromTD.neighbor[fromB]) {
                if (fromB1 == p) {
                    continue;
                }
                final int b1 = fillTDFromTD(fromTD, fromB1, fromB, conv, td);
                td.addEdge(b, b1);
            }
            return b;
        }

        int findBagContaining(final TreeDecomposition td, final XBitSet vs) {
            for (int b = 1; b <= td.nb; b++) {
                if (vs.isSubset(td.bagAt(b))) {
                    return b;
                }
            }
            return -1;
        }

        PMC bestCap() {
            if (caps == null) {
                return null;
            }
            PMC best = null;
            int width = 0;
            for (final PMC cap : caps) {
                final int w = cap.width();
                if (best == null || w < width) {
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
        public boolean equals(final Object x) {
            final Block f = (Block) x;
            return vertices.equals(f.vertices);
        }

        @Override
        public int compareTo(final Block f) {
            if (trial != f.trial) {
                return trial - f.trial;
            }
            return -XBitSet.cardinalityComparator.compare(vertices, f.vertices);
        }

        @Override
        public String toString() {
            final StringBuilder sb = new StringBuilder();
            sb.append("Block: separator ").append(separator).append(" vertices ").append(vertices).append(" width ").append(width).append(" sieved ").append(sieved).append(" queued ").append(queued);
            if (caps != null) {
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

        PMC(final XBitSet separator) {
            assert g.isPMC(separator);
            this.separator = separator;
            final ArrayList<XBitSet> components = g.separatedComponents(separator);
            components.sort((c1, c2) -> -XBitSet.cardinalityComparator.compare(c1, c2));
            iBlocks = new Block[components.size()];
            for (int i = 0; i < iBlocks.length; i++) {
                iBlocks[i] = makeBlock(components.get(i));
            }

            final XBitSet inner = smallInner();
            if (inner == null) {
                toCap = makeBlock(g.all);
            } else {
                toCap = makeBlock(inner);
                final ArrayList<Block> iBlockList = new ArrayList<>();
                for (final Block block : iBlocks) {
                    if (block.vertices.isSubset(inner)) {
                        iBlockList.add(block);
                    }
                }
                iBlocks = iBlockList.toArray(new Block[0]);
            }

            toCap.addCap(this);
        }

        XBitSet smallInner() {
            final Set<XBitSet> seps = new HashSet<>();
            for (final Block iBlock : iBlocks) {
                seps.add(iBlock.separator);
            }
            final XBitSet[] sa = seps.toArray(new XBitSet[0]);
            Arrays.sort(sa, (s1, s2) -> -XBitSet.cardinalityComparator.compare(s1, s2));
            for (final XBitSet sep : sa) {
                final XBitSet inner = innerOf(sep);
                if (inner != null) {
                    return inner;
                }
            }
            return null;
        }

        XBitSet innerOf(final XBitSet sep) {
            final Iterable<XBitSet> fulls = g.fullComponents(sep);
            XBitSet largest = null;
            XBitSet inner = null;
            for (final XBitSet full : fulls) {
                if (full.intersects(separator)) {
                    inner = full;
                }
                if (largest == null || XBitSet.cardinalityComparator.compare(full, largest) > 0) {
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
            final int w = width();
            if (w < toCap.width) {
                toCap.width = w;
            }
        }

        int width() {
            int width = separator.cardinality() - 1;
            for (final Block block : iBlocks) {

                if (block.width > width) {
                    width = block.width;
                }
            }
            if (width < toCap.width) {
                toCap.width = width;
            }
            return width;
        }

        void collectConducives(final Set<XBitSet> result) {
            if (result.contains(separator)) {
                return;
            }
            result.add(separator);
            for (final Block f : iBlocks) {
                final PMC cap = f.bestCap();
                if (cap != null) {
                    f.bestCap().collectConducives(result);
                } else {
                    final LocalGraph local = f.localGraph();
                    final TreeDecomposition td = greedyDecomposition(local.h);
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
