package io.github.twalgor.recursive;

import io.github.twalgor.btdp.Value;
import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.TreeDecomposition;
import io.github.twalgor.common.XBitSet;

import java.util.*;

class ContractionBT {
    private final Graph g;
    private final Minor minor;


    private final Map<XBitSet, Block> blocksMap;
    private final Map<XBitSet, PMC> pmcsMap;


    private Value btValue;
    private Set<XBitSet> usedPMCs;

    ContractionBT(Graph g, Minor minor, Iterable<XBitSet> pmcs) {
        this.g = g;
        this.minor = minor;
        blocksMap = new HashMap<>();
        pmcsMap = new HashMap<>();
        for (XBitSet pmc : pmcs) {
            makePMC(pmc);
        }
    }

    private static void contractTD(TreeDecomposition td, Minor minor) {
        for (int b = 1; b <= td.nb; b++) {
            XBitSet bag = new XBitSet(td.bags[b]);
            td.bags[b] = bag.convert(minor.map).toArray();
        }
        td.g = minor.getGraph();
        td.width = 0;
        for (int b = 1; b <= td.nb; b++) {
            if (td.bags[b].length > td.width + 1) {
                td.width = td.bags[b].length - 1;
            }
        }
    }

    public TreeDecomposition firstTD() {
        btDP();
        usedPMCs = new HashSet<>();
        for (PMC p : pmcsMap.values()) {
            if (p.valueFor(g.all).equals(btValue)) {
                TreeDecomposition td = p.getUncontractedTD();
                for (XBitSet pmc : td.setOfBags()) {

                    usedPMCs.add(pmc);
                }
                contractTD(td, minor);
                return td;
            }
        }

        return null;
    }

    public TreeDecomposition anotherTD() {
        for (PMC p : pmcsMap.values()) {
            if (p.valueFor(g.all).equals(btValue) && !usedPMCs.contains(p.separator)) {
                TreeDecomposition td = p.getUncontractedTD();
                usedPMCs.addAll(td.setOfBags());
                contractTD(td, minor);
                return td;
            }
        }
        return null;
    }

    private void btDP() {
        Block[] fa = blocksMap.values().toArray(new Block[0]);
        Arrays.sort(fa);

        for (Block f : fa) {
            f.evaluate();
        }

        btValue = new Value(g.n - 1, 1);
        for (PMC p : pmcsMap.values()) {
            Value val = p.valueFor(g.all);
            if (0 > val.compareTo(this.btValue)) {
                btValue = val;
            }
        }
    }

    private void makePMC(XBitSet separator) {
        PMC p = pmcsMap.get(separator);
        if (null == p) {
            p = new PMC(separator);
            pmcsMap.put(separator, p);
        }
    }

    private Block makeBlock(XBitSet component) {
        Block f = blocksMap.get(component);
        if (null == f) {
            f = new Block(component);
            blocksMap.put(component, f);
        }
        return f;
    }

    private int weightOf(XBitSet vs) {
        XBitSet vs1 = vs.convert(minor.map);
        return vs1.cardinality() - 1;
    }

    class Block implements Comparable<Block> {
        final XBitSet component;
        final XBitSet separator;
        Set<PMC> caps;
        Value value;

        Block(XBitSet component) {
            this(component, g.neighborSet(component));
        }

        Block(XBitSet component, XBitSet separator) {
            this.component = component;
            this.separator = separator;
            g.fullComponents(separator);

        }

        void evaluate() {
            int w = weightOf(component.unionWith(separator));
            value = new Value(w, 1);
            if (null != this.caps) {
                for (PMC cap : caps) {
                    Value val = cap.valueFor(component);
                    if (0 > val.compareTo(this.value)) {
                        value = val;
                    }
                }
            }
        }


        void addCap(PMC cap) {
            if (null == this.caps) {
                caps = new HashSet<>();
            }
            caps.add(cap);
        }

        int fillTD(TreeDecomposition td) {
            if (null == this.caps) {
                return td.addBag(separator.unionWith(component).toArray());
            }

            PMC cap = bestCap();
            int b = td.addBag(cap.separator.toArray());
            for (Block f : cap.subblocks) {
                if (f.component.isSubset(component)) {
                    int b1 = f.fillTD(td);
                    td.addEdge(b, b1);
                }
            }
            return b;
        }


        PMC bestCap() {

            PMC best = null;
            for (PMC cap : caps) {
                if (null == best || 0 > cap.valueFor(this.component).compareTo(best.valueFor(this.component))) {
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
        public boolean equals(Object x) {
            Block f = (Block) x;
            return component.equals(f.component);
        }

        @Override
        public int compareTo(Block f) {
            return XBitSet.cardinalityComparator.compare(component, f.component);
        }

        @Override
        public String toString() {
            StringBuilder sb = new StringBuilder();
            sb.append("iBlock: separator ").append(separator).append(" vertices ").append(component).append(" value ").append(value);
            if (null != this.caps) {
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

        PMC(XBitSet separator) {
            this.separator = separator;

            ArrayList<XBitSet> components = g.separatedComponents(separator);
            components.sort(XBitSet.cardinalityComparator);

            Collection<XBitSet> minSeps = new HashSet<>();
            subblocks = new Block[components.size()];
            for (int i = 0; i < components.size(); i++) {
                subblocks[i] = makeBlock(components.get(i));
                minSeps.add(subblocks[i].separator);
            }

            for (XBitSet sep : minSeps) {
                toCap = innerBlock(sep);
                toCap.addCap(this);
            }

            weight = weightOf(separator);
        }

        TreeDecomposition getUncontractedTD() {
            TreeDecomposition td = new TreeDecomposition(0, 0, g);
            int r = td.addBag(separator.toArray());
            for (Block block : subblocks) {
                int b = block.fillTD(td);
                td.addEdge(r, b);
            }
            return td;
        }

        Block innerBlock(XBitSet sep) {
            XBitSet remSep = separator.subtract(sep);

            XBitSet union = (XBitSet) remSep.clone();
            for (Block b : subblocks) {
                if (b.separator.intersects(remSep)) {
                    union.or(b.component);
                }
            }
            return makeBlock(union);
        }

        Value valueFor(XBitSet component) {
            Value val = new Value(weight, 1);
            for (Block ib : subblocks) {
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
        public boolean equals(Object x) {
            PMC p = (PMC) x;
            return separator.equals(p.separator);
        }
    }
}
