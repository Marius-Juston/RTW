package io.github.twalgor.ulb;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;

import java.util.ArrayList;
import java.util.Collection;
import java.util.HashSet;
import java.util.Set;

class MinSepsConstrained {
    private final Graph g;
    private final Graph constrainer;
    public Set<XBitSet> minSeps;

    MinSepsConstrained(final Graph g, final Graph constrainer) {
        this.g = g;
        this.constrainer = constrainer;

    }


    public void generate() {
        minSeps = new HashSet<>();

        XBitSet aExcluded = new XBitSet(g.n);
        for (int a = 0; a < g.n; a++) {
            final XBitSet aSide = new XBitSet(new int[]{a});
            final XBitSet bSide = g.all.subtract(g.neighborSet[a]);
            bSide.clear(a);
            final XBitSet sFixed = g.neighborSet[a].intersectWith(aExcluded);
            if (!constrainer.isClique(sFixed)) {
                continue;
            }
            generateFrom(a, aSide, bSide, g.neighborSet[a],
                    sFixed, aExcluded, "");
            aExcluded.set(a);
        }
    }

    private void generateFrom(final int a, final XBitSet aSide, final XBitSet rest, final XBitSet separator, final XBitSet sFixed,
                              final XBitSet aExcluded, final String indent) {

        assert g.neighborSet(aSide).equals(separator);
        final Collection<XBitSet> fulls = new ArrayList<>();
        final Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(rest, separator, fulls, nonFulls);

        for (final XBitSet full : fulls) {

            branch(a, aSide, full, separator, sFixed, aExcluded, indent);
        }

        for (final XBitSet bCompo : nonFulls) {
            final XBitSet sep = g.neighborSet(bCompo);
            if (!sFixed.isSubset(sep)) {
                continue;
            }
            final XBitSet rest1 = g.all.subtract(bCompo);
            rest1.andNot(sep);
            final Iterable<XBitSet> compos = g.componentsOf(rest1);
            for (final XBitSet c : compos) {
                if (c.get(a)) {
                    if (!c.intersects(aExcluded)) {
                        branch(a, c, bCompo, sep, sFixed, aExcluded, indent);
                    }
                    break;
                }
            }
        }
    }

    private void branch(final int a, final XBitSet aSide, final XBitSet bSide, final XBitSet separator,
                        final XBitSet sFixed, final XBitSet aExcluded,
                        final String indent) {

        final int nA = aSide.cardinality();
        final int nS = separator.cardinality();
        if ((nA << 1) + nS > g.n) {
            return;
        }

        assert sFixed.isSubset(separator);
        assert constrainer.isClique(sFixed);
        assert g.neighborSet(aSide).equals(separator);
        assert g.neighborSet(bSide).equals(separator);

        if (sFixed.equals(separator)) {
            minSeps.add(sFixed);
            return;
        }

        final XBitSet toDecide = separator.subtract(sFixed);
        assert !toDecide.intersects(aExcluded);

        assert !toDecide.isEmpty();

        final int v = toDecide.nextSetBit(0);
        final XBitSet rest = bSide.subtract(g.neighborSet[v]);
        final XBitSet nb = g.neighborSet[v].subtract(separator);
        nb.andNot(aSide);
        final XBitSet separator1 = separator.removeBit(v).unionWith(nb);
        final XBitSet sFixed1 = sFixed.unionWith(nb.intersectWith(aExcluded));
        if (constrainer.isClique(sFixed1)) {
            generateFrom(a, aSide.addBit(v), rest,
                    separator1, sFixed1, aExcluded, indent + " ");
        }
        if (constrainer.isClique(sFixed.addBit(v))) {
            branch(a, aSide, bSide, separator, sFixed.addBit(v), aExcluded, indent + " ");
        }
    }

}

