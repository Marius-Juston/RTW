package io.github.twalgor.recursive;

import io.github.twalgor.btdp.Value;
import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.TreeDecomposition;
import io.github.twalgor.common.XBitSet;

import java.util.*;

class UncontractionBT {
    private final Graph g;
    private final Minor minor;
    private final Graph h;
    private final Map<XBitSet, Block> blocksMap;
    private final Map<XBitSet, PMC> pmcsMap;
    private Value btValue;
    private Set<XBitSet> usedPMCs;

    UncontractionBT(final Graph g, final Minor minor, final Set<XBitSet> pmcs) {
        this.g = g;
        this.minor = minor;
        h = minor.getGraph();

        blocksMap = new HashMap<>();
        pmcsMap = new HashMap<>();
        for (final XBitSet pmc : pmcs) {
            makePMC(pmc);
        }
        btDP();
    }

    private static XBitSet uncontract(final XBitSet vs, final Minor minor) {
        final XBitSet u = new XBitSet();
        for (final int v : vs.toArray()) {
            u.or(minor.components[v]);
        }
        return u;
    }

    public TreeDecomposition firstTD() {
//    System.out.println("btValue " + btValue);
        usedPMCs = new HashSet<>();
        for (final PMC p : pmcsMap.values()) {
//      System.out.println("value for all " + p.valueFor(h.all) + " p " + p);
            if (p.valueFor(h.all).equals(btValue)) {
                final TreeDecomposition td = p.getRawTD();
                usedPMCs.addAll(td.setOfBags());
                uncontractTD(td, minor);
                return td;
            }
        }
        return null;
    }

    public TreeDecomposition anotherTD() {
        for (final PMC p : pmcsMap.values()) {
            if (p.valueFor(h.all).equals(btValue) &&
                    !usedPMCs.contains(p.separator)) {
                final TreeDecomposition td = p.getRawTD();
                usedPMCs.addAll(td.setOfBags());
                uncontractTD(td, minor);
                return td;
            }
        }
        return null;
    }

    private void uncontractTD(final TreeDecomposition td, final Minor minor) {
        assert td.g == h;
        for (int b = 1; b <= td.nb; b++) {
            final XBitSet bag = new XBitSet(td.bags[b]);
            td.bags[b] = uncontract(bag, minor).toArray();
        }
        td.g = g;
        td.width = 0;
        for (int b = 1; b <= td.nb; b++) {
            if (td.bags[b].length > td.width + 1) {
                td.width = td.bags[b].length - 1;
            }
        }
    }

    private void btDP() {
        final Block[] fa = blocksMap.values().toArray(new Block[0]);
        Arrays.sort(fa);

        for (final Block f : fa) {
            f.evaluate();
        }

        btValue = null;
        for (final PMC p : pmcsMap.values()) {
            final Value val = p.valueFor(h.all);
            if (btValue == null || val.compareTo(btValue) < 0) {
//        System.out.println("* value for all " + p.valueFor(h.all) + " p " + p);
                btValue = val;
            }
        }
        if (btValue == null) {
            System.out.println("the set of pmcs is infeasible ");
            for (final Block f : fa) {
                System.out.println(f);
            }
            assert false;
        }
    }

    private void makePMC(final XBitSet separator) {
        PMC p = pmcsMap.get(separator);
        if (p == null) {
            p = new PMC(separator);
            pmcsMap.put(separator, p);
        }
    }

    private Block makeBlock(final XBitSet component) {
        Block f = blocksMap.get(component);
        if (f == null) {
            f = new Block(component);
            blocksMap.put(component, f);
        }
        return f;
    }

    private int weightOf(final XBitSet vs) {
        final XBitSet vs1 = uncontract(vs, minor);
        int w = 2 * (vs1.cardinality() - 1);
        if (!g.isPMC(vs1)) {
            w--;
        }
        return w;
    }

    class Block implements Comparable<Block> {
        final XBitSet component;
        final XBitSet separator;
        Set<PMC> caps;
        Value value;

        Block(final XBitSet component) {
            this(component, h.neighborSet(component));
        }

        Block(final XBitSet component, final XBitSet separator) {
            this.component = component;
            this.separator = separator;
            final List<XBitSet> fulls = h.fullComponents(separator);
            assert component.equals(h.all) || fulls.size() >= 2;
        }

        void evaluate() {
            final int w = weightOf(component.unionWith(separator));
            value = new Value(w, 1);
            if (caps != null) {
                for (final PMC cap : caps) {
                    final Value val = cap.valueFor(component);
                    if (val.compareTo(value) < 0) {
                        value = val;
                    }
                }
            }
        }


        void addCap(final PMC cap) {
            if (caps == null) {
                caps = new HashSet<>();
            }
            caps.add(cap);
        }

        int fillTD(final TreeDecomposition td) {
            if (caps == null) {
                return td.addBag(separator.unionWith(component).toArray());
            }

            final PMC cap = bestCap();
            final int b = td.addBag(cap.separator.toArray());
            for (final Block f : cap.subblocks) {
                if (f.component.isSubset(component)) {
                    final int b1 = f.fillTD(td);
                    td.addEdge(b, b1);
                }
            }
            return b;
        }


        PMC bestCap() {
            assert caps != null : this;
            PMC best = null;
            for (final PMC cap : caps) {
                if (best == null ||
                        cap.valueFor(component).compareTo(best.valueFor(component)) < 0) {
                    best = cap;
                }
            }
            return best;
        }

        @Override
        public int hashCode() {
            return component.hashCode();
        }

        @Override
        public boolean equals(final Object x) {
            final Block f = (Block) x;
            return component.equals(f.component);
        }

        @Override
        public int compareTo(final Block f) {
            return XBitSet.cardinalityComparator.compare(component, f.component);
        }

        @Override
        public String toString() {
            final StringBuilder sb = new StringBuilder();
            sb.append("Block: separator ").append(separator).append(" vertices ").append(component).append(" value ").append(value);
            if (caps != null) {
                sb.append(" ").append(caps.size()).append(" caps");
            } else {
                sb.append(" caps null");
            }
            return sb.toString();
        }
    }

    class PMC {
        final XBitSet separator;
        Block[] subblocks;
        Block toCap;
        int weight;

        PMC(final XBitSet separator) {
            this.separator = separator;
            assert h.isPMC(separator);
            final ArrayList<XBitSet> components = h.separatedComponents(separator);
            components.sort(XBitSet.cardinalityComparator);

            final Collection<XBitSet> minSeps = new HashSet<>();
            subblocks = new Block[components.size()];
            for (int i = 0; i < components.size(); i++) {
                subblocks[i] = makeBlock(components.get(i));
                minSeps.add(subblocks[i].separator);
            }

            for (final XBitSet sep : minSeps) {
                toCap = innerBlock(sep);
                toCap.addCap(this);
            }

            weight = weightOf(separator);
        }

        TreeDecomposition getRawTD() {
            final TreeDecomposition td = new TreeDecomposition(0, 0, h);
            final int r = td.addBag(separator.toArray());
            for (final Block block : subblocks) {
                final int b = block.fillTD(td);
                td.addEdge(r, b);
            }
            return td;
        }

        Block innerBlock(final XBitSet sep) {
            final XBitSet remSep = separator.subtract(sep);
            assert !remSep.isEmpty();
            final XBitSet union = (XBitSet) remSep.clone();
            for (final Block b : subblocks) {
                if (b.separator.intersects(remSep)) {
                    union.or(b.component);
                }
            }
            return makeBlock(union);
        }

        Value valueFor(final XBitSet component) {
            final Value val = new Value(weight, 1);
            for (final Block ib : subblocks) {
                if (ib.component.isSubset(component)) {
                    val.add(ib.value);
                }
            }
            return val;
        }

        @Override
        public String toString() {
            return "pmc " + separator + " " + subblocks.length + " subblocks";
        }

        @Override
        public int hashCode() {
            return separator.hashCode();
        }

        @Override
        public boolean equals(final Object x) {
            final PMC p = (PMC) x;
            return separator.equals(p.separator);
        }
    }
}
