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

    private PIDImprover(final Graph g) {
        this.g = g;

        blockMap = new HashMap<>();
        pmcMap = new HashMap<>();
        queue = new PriorityQueue<>();
        whole = makeBlock(g.all);
    }

    public PIDImprover(final Graph g, final Iterable<XBitSet> pmcs) {
        this(g);
        importPMCs(pmcs);
    }

    static TreeDecomposition greedyDecomposition(final Graph h) {
        final Graph t = h.copy();
        final MMAF mmaf = new MMAF(t);
        mmaf.triangulate();
        final TreeDecomposition td = Chordal.chordalToTD(t);
        td.g = h;
        return td;
    }


    private void importPMCs(final Iterable<? extends XBitSet> pmcs) {
        for (final XBitSet pmc : pmcs) {
            makePMC(pmc);
        }
        doDP();
    }

    public Set<XBitSet> pmcs() {
        final Set<XBitSet> pmcs = new HashSet<>();
        for (final PMC p : pmcMap.values()) {
            pmcs.add(p.separator);
        }
        return pmcs;
    }

    private void doDP() {
        for (final PMC p : pmcMap.values()) {
            p.registerAsCap();
        }

        final Block[] ba = blockMap.values().toArray(new Block[0]);

        Arrays.sort(ba, (b1, b2) ->
                XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));

        for (final Block block : ba) {
            block.evaluate();
        }
        if (whole.value != null &&
                (opt == null || whole.value.compareTo(opt) < 0)) {
            opt = whole.value;
        }
    }

    public void improve(final int budget) {
        assert opt != null;
        this.budget = budget;
        nTicks = 0;

        subfeasiblesSieve = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            subfeasiblesSieve[v] = new SubblockSieve(g, opt.width + 1);
        }

        queue = new PriorityQueue<>();

        for (final Block block : blockMap.values()) {
            if (block.value != null &&
                    block.value.compareTo(opt) < 0) {
                queue.add(block);
                final int v0 = block.vertices.nextSetBit(0);
                subfeasiblesSieve[v0].add(block.vertices, block.separator);
            }
        }

        while (!queue.isEmpty() && nTicks < budget) {
            final Block toProcess = queue.remove();
            toProcess.process();
        }
        doDP();
    }


    private void makePMC(final XBitSet separator) {
        PMC p = pmcMap.get(separator);
        if (p == null) {
            p = new PMC(separator);
            pmcMap.put(separator, p);
        }
    }

    private Block makeBlock(final XBitSet component) {
        Block f = blockMap.get(component);
        if (f == null) {
            f = new Block(component);
            blockMap.put(component, f);
            if (newBlocks != null) {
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

        Block(final XBitSet vertices) {
            this(vertices, g.neighborSet(vertices));
        }

        Block(final XBitSet vertices, final XBitSet separator) {
            this.vertices = vertices;
            this.separator = separator;
        }

        void evaluate() {
            final int n = vertices.unionWith(separator).cardinality();
            value = new Value(n - 1, 1);
            if (caps != null) {
                for (final PMC cap : caps) {
                    final Value val = cap.valueFor(vertices);
                    if (val != null && val.compareTo(value) < 0) {
                        value = val;
                    }
                }
            }
        }

        void process() {
            newBlocks = new HashSet<>();
            final XBitSet rest = g.all.subtract(vertices).subtract(separator);
            search(rest, separator);
            final Block[] ba = newBlocks.toArray(new Block[0]);
            Arrays.sort(ba, (b1, b2) ->
                    XBitSet.cardinalityComparator.compare(b1.vertices, b2.vertices));
            for (final Block block : ba) {
                assert block.separator.cardinality() <= opt.width;
                final Value oldVal = block.value;
                block.evaluate();
                if (oldVal == null && block.value.compareTo(value) < 0) {
                    final int v0 = block.vertices.nextSetBit(0);
                    subfeasiblesSieve[v0].add(block.vertices, block.separator);
                    queue.add(block);
                }
            }
        }

        void search(final XBitSet scope, final XBitSet sep) {
            nTicks++;
            if (nTicks > budget) {
                return;
            }
            assert sep.cardinality() <= opt.width;

            final int v0 = scope.nextSetBit(0);
            final Iterable<XBitSet> candidates = subfeasiblesSieve[v0].get(scope, sep);

            for (final XBitSet cand : candidates) {
                assert cand.isSubset(scope);
                final XBitSet candSep = g.neighborSet(cand);
                final XBitSet rest = scope.subtract(cand).subtract(candSep);
                final XBitSet unionSep = sep.unionWith(candSep);
                assert unionSep.cardinality() <= opt.width + 1 :
                        opt + " " + sep + " " + candSep + " " + unionSep;
                tryUnion(rest, unionSep);
            }

            if (sep.cardinality() <= opt.width) {
                tryUnion(scope.removeBit(v0), sep.addBit(v0));
            }
        }

        void tryUnion(final XBitSet rest, final XBitSet unionSep) {
            final Iterable<XBitSet> components = g.componentsOf(rest);
            final ArrayList<XBitSet> fulls = new ArrayList<>();
            for (final XBitSet compo : components) {
                if (g.neighborSet(compo).equals(unionSep)) {
                    fulls.add(compo);
                } else {
                    final Block block = makeBlock(compo);
                    if (block.value == null) {
                        final LocalGraph local = block.localGraph();
                        final TreeDecomposition td = greedyDecomposition(local.h);
                        if (td.width < opt.width) {
                            for (final XBitSet bag : td.setOfBags()) {
                                final XBitSet pmc = bag.convert(local.inv);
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
            } else if (fulls.size() == 1 && unionSep.cardinality() <= opt.width) {
                search(fulls.get(0), unionSep);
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
            final int c = XBitSet.cardinalityComparator.compare(vertices, f.vertices);
            if (c != 0) {
                return -c;
            }
            return value.compareTo(f.value);
        }

        @Override
        public String toString() {
            final StringBuilder sb = new StringBuilder();
            sb.append("Block: separator ").append(separator).append(" vertices ").append(vertices).append(" value ").append(value);
            if (caps != null) {
                sb.append(" caps ").append(caps.size());
            }
            return sb.toString();
        }

        Block theOtherBlock(final XBitSet sep) {
            final List<XBitSet> fulls = g.fullComponents(separator);
            assert fulls.size() >= 2;
            for (final XBitSet full : fulls) {
                if (full.intersects(sep)) {
                    return makeBlock(full);
                }
            }
            assert false;
            return null;
        }

        boolean isSmall() {
            return 2 * vertices.cardinality() + separator.cardinality() <= g.n;
        }
    }

    class PMC {
        final XBitSet separator;
        final Block[] blocks;

        PMC(final XBitSet separator) {
            this.separator = separator;
            final List<XBitSet> components = g.separatedComponents(separator);
            components.sort(XBitSet.cardinalityComparator);
            blocks = new Block[components.size()];
            int i = 0;
            for (final XBitSet compo : components) {
                blocks[i++] = makeBlock(compo);
            }
        }

        void registerAsCap() {
            for (final Block block : innerBlocks()) {
                assert block != null;
                block.addCap(this);
            }
            if (allBlocksSmall()) {
                whole.addCap(this);
            }
        }

        boolean allBlocksSmall() {
            for (final Block block : blocks) {
                if (!block.isSmall()) {
                    return false;
                }
            }
            return true;
        }

        Set<Block> innerBlocks() {
            final Set<Block> result = new HashSet<>();
            for (final Block block : blocks) {
                final Block theOther = block.theOtherBlock(separator);
                assert theOther != null;
                result.add(theOther);
            }
            return result;
        }


        Value valueFor(final XBitSet component) {
//      System.out.println("value for " + component + " " + this);
            final Value val = new Value(separator.cardinality() - 1, 1);
//      System.out.println("initial value " + val);
            for (final Block f : blocks) {
                if (f.vertices.isSubset(component)) {
//          System.out.println(" block " + f);
                    if (f.value == null) {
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
