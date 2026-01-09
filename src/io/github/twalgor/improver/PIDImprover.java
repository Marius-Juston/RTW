package io.github.twalgor.improver;

import io.github.twalgor.btdp.Value;
import io.github.twalgor.common.*;
import io.github.twalgor.greedy.MMAF;
import io.github.twalgor.sieve.SubblockSieve;

import java.util.*;

public class PIDImprover {
    private final Map<XBitSet, PMC> pmcMap;
    private final Graph g;
    private final Map<XBitSet, Block> blockMap;
    private final Block whole;
    public Value opt;
    private int budget;
    private Set<Block> newBlocks;
    private SubblockSieve[] subfeasiblesSieve;
    private Queue<Block> queue;
    private int nTicks;

    private PIDImprover(Graph g) {
        this.g = g;

        blockMap = new HashMap<>();
        pmcMap = new HashMap<>();
        queue = new PriorityQueue<>();
        whole = makeBlock(g.all);
    }

    public PIDImprover(Graph g, Iterable<XBitSet> pmcs) {
        this(g);
        importPMCs(pmcs);
    }

    static TreeDecomposition greedyDecomposition(Graph h) {
        Graph t = h.copy();
        MMAF mmaf = new MMAF(t);
        mmaf.triangulate();
        TreeDecomposition td = Chordal.chordalToTD(t);
        td.g = h;
        return td;
    }


    private void importPMCs(Iterable<? extends XBitSet> pmcs) {
        for (XBitSet pmc : pmcs) {
            makePMC(pmc);
        }
        doDP();
    }

    public Set<XBitSet> pmcs() {
        Set<XBitSet> pmcs = new HashSet<>();
        for (PMC p : pmcMap.values()) {
            pmcs.add(p.separator);
        }
        return pmcs;
    }

    private void doDP() {
        for (PMC p : pmcMap.values()) {
            p.registerAsCap();
        }

        Block[] ba = blockMap.values().toArray(new Block[0]);

        Arrays.sort(ba, (b1, b2) ->
                XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));

        for (Block block : ba) {
            block.evaluate();
        }
        if (null != this.whole.value &&
                (null == this.opt || 0 > this.whole.value.compareTo(this.opt))) {
            opt = whole.value;
        }
    }

    public void improve(int budget) {

        this.budget = budget;
        nTicks = 0;

        subfeasiblesSieve = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            subfeasiblesSieve[v] = new SubblockSieve(g, opt.width + 1);
        }

        queue = new PriorityQueue<>();

        for (Block block : blockMap.values()) {
            if (null != block.value &&
                    0 > block.value.compareTo(this.opt)) {
                queue.add(block);
                int v0 = block.vertices.nextSetBit(0);
                subfeasiblesSieve[v0].add(block.vertices, block.separator);
            }
        }

        while (!queue.isEmpty() && nTicks < budget) {
            Block toProcess = queue.remove();
            toProcess.process();
        }
        doDP();
    }


    private void makePMC(XBitSet separator) {
        PMC p = pmcMap.get(separator);
        if (null == p) {
            p = new PMC(separator);
            pmcMap.put(separator, p);
        }
    }

    private Block makeBlock(XBitSet component) {
        Block f = blockMap.get(component);
        if (null == f) {
            f = new Block(component);
            blockMap.put(component, f);
            if (null != this.newBlocks) {
                newBlocks.add(f);
            }
        }
        return f;
    }

    class Block implements Comparable<Block> {
        final XBitSet vertices;
        final XBitSet separator;
        Value value;
        Set<PMC> caps;

        Block(XBitSet vertices) {
            this(vertices, g.neighborSet(vertices));
        }

        Block(XBitSet vertices, XBitSet separator) {
            this.vertices = vertices;
            this.separator = separator;
        }

        void evaluate() {
            int n = vertices.unionWith(separator).cardinality();
            value = new Value(n - 1, 1);
            if (null != this.caps) {
                for (PMC cap : caps) {
                    Value val = cap.valueFor(vertices);
                    if (null != val && 0 > val.compareTo(this.value)) {
                        value = val;
                    }
                }
            }
        }

        void process() {
            newBlocks = new HashSet<>();
            XBitSet rest = g.all.subtract(vertices).subtract(separator);
            search(rest, separator);
            Block[] ba = newBlocks.toArray(new Block[0]);
            Arrays.sort(ba, (b1, b2) ->
                    XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));
            for (Block block : ba) {

                Value oldVal = block.value;
                block.evaluate();
                if (null == oldVal && 0 > block.value.compareTo(this.value)) {
                    int v0 = block.vertices.nextSetBit(0);
                    subfeasiblesSieve[v0].add(block.vertices, block.separator);
                    queue.add(block);
                }
            }
        }

        void search(XBitSet scope, XBitSet sep) {
            nTicks++;
            if (nTicks > budget) {
                return;
            }


            int v0 = scope.nextSetBit(0);
            Iterable<XBitSet> candidates = subfeasiblesSieve[v0].get(scope, sep);

            for (XBitSet cand : candidates) {

                XBitSet candSep = g.neighborSet(cand);
                XBitSet rest = scope.subtract(cand).subtract(candSep);
                XBitSet unionSep = sep.unionWith(candSep);
                tryUnion(rest, unionSep);
            }

            if (sep.cardinality() <= opt.width) {
                tryUnion(scope.removeBit(v0), sep.addBit(v0));
            }
        }

        void tryUnion(XBitSet rest, XBitSet unionSep) {
            Iterable<XBitSet> components = g.componentsOf(rest);
            ArrayList<XBitSet> fulls = new ArrayList<>();
            for (XBitSet compo : components) {
                if (g.neighborSet(compo).equals(unionSep)) {
                    fulls.add(compo);
                } else {
                    Block block = makeBlock(compo);
                    if (null == block.value) {
                        LocalGraph local = block.localGraph();
                        TreeDecomposition td = greedyDecomposition(local.h);
                        if (td.width < opt.width) {
                            for (XBitSet bag : td.setOfBags()) {
                                XBitSet pmc = bag.convert(local.inv);
                                makePMC(pmc);
                            }
                        }
                    }
                }
            }

            if (fulls.isEmpty()) {
                if (g.isPMC(unionSep)) {
                    makePMC(unionSep);
                }
            } else if (1 == fulls.size() && unionSep.cardinality() <= opt.width) {
                search(fulls.get(0), unionSep);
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
            int c = XBitSet.cardinalityComparator.compare(vertices, f.vertices);
            if (0 != c) {
                return -c;
            }
            return value.compareTo(f.value);
        }

        @Override
        public String toString() {
            StringBuilder sb = new StringBuilder();
            sb.append("Block: separator ").append(separator).append(" vertices ").append(vertices).append(" value ").append(value);
            if (null != this.caps) {
                sb.append(" caps ").append(caps.size());
            }
            return sb.toString();
        }

        Block theOtherBlock(XBitSet sep) {
            List<XBitSet> fulls = g.fullComponents(separator);

            for (XBitSet full : fulls) {
                if (full.intersects(sep)) {
                    return makeBlock(full);
                }
            }

            return null;
        }

        boolean isSmall() {
            return 2 * vertices.cardinality() + separator.cardinality() <= g.n;
        }
    }

    class PMC {
        final XBitSet separator;
        final Block[] blocks;

        PMC(XBitSet separator) {
            this.separator = separator;
            List<XBitSet> components = g.separatedComponents(separator);
            components.sort(XBitSet.cardinalityComparator);
            blocks = new Block[components.size()];
            int i = 0;
            for (XBitSet compo : components) {
                blocks[i] = makeBlock(compo);
                i++;
            }
        }

        void registerAsCap() {
            for (Block block : innerBlocks()) {

                block.addCap(this);
            }
            if (allBlocksSmall()) {
                whole.addCap(this);
            }
        }

        boolean allBlocksSmall() {
            for (Block block : blocks) {
                if (!block.isSmall()) {
                    return false;
                }
            }
            return true;
        }

        Set<Block> innerBlocks() {
            Set<Block> result = new HashSet<>();
            for (Block block : blocks) {
                Block theOther = block.theOtherBlock(separator);

                result.add(theOther);
            }
            return result;
        }


        Value valueFor(XBitSet component) {
//      System.out.println("value for " + component + " " + this);
            Value val = new Value(separator.cardinality() - 1, 1);
//      System.out.println("initial value " + val);
            for (Block f : blocks) {
                if (f.vertices.isSubset(component)) {
//          System.out.println(" block " + f);
                    if (null == f.value) {
                        return null;
                    }
                    val.add(f.value);
//          System.out.println("value now " + val);
                }
            }
            return val;
        }

        @Override
        public String toString() {
            return "pmc " + separator + " " + blocks.length + " blocks";
        }
    }

}
