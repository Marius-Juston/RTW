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

    MinSepsConstrained(Graph g, Graph constrainer) {
        this.g = g;
        this.constrainer = constrainer;

    }


    public void generate() {
        minSeps = new HashSet<>();

        XBitSet aExcluded = new XBitSet(g.n);
        for (int a = 0; a < g.n; a++) {
            XBitSet aSide = new XBitSet(new int[]{a});
            XBitSet bSide = g.all.subtract(g.neighborSet[a]);
            bSide.clear(a);
            XBitSet sFixed = g.neighborSet[a].intersectWith(aExcluded);
            if (!constrainer.isClique(sFixed)) {
                continue;
            }
            generateFrom(a, aSide, bSide, g.neighborSet[a],
                    sFixed, aExcluded, "");
            aExcluded.set(a);
        }
    }

    private void generateFrom(int a, XBitSet aSide, XBitSet rest, XBitSet separator, XBitSet sFixed,
                              XBitSet aExcluded, String indent) {


        Collection<XBitSet> fulls = new ArrayList<>();
        Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(rest, separator, fulls, nonFulls);

        for (XBitSet full : fulls) {

            branch(a, aSide, full, separator, sFixed, aExcluded, indent);
        }

        for (XBitSet bCompo : nonFulls) {
            XBitSet sep = g.neighborSet(bCompo);
            if (!sFixed.isSubset(sep)) {
                continue;
            }
            XBitSet rest1 = g.all.subtract(bCompo);
            rest1.andNot(sep);
            Iterable<XBitSet> compos = g.componentsOf(rest1);
            for (XBitSet c : compos) {
                if (c.get(a)) {
                    if (!c.intersects(aExcluded)) {
                        branch(a, c, bCompo, sep, sFixed, aExcluded, indent);
                    }
                    break;
                }
            }
        }
    }

    private void branch(int a, XBitSet aSide, XBitSet bSide, XBitSet separator,
                        XBitSet sFixed, XBitSet aExcluded,
                        String indent) {

        int nA = aSide.cardinality();
        int nS = separator.cardinality();
        if ((nA << 1) + nS > g.n) {
            return;
        }


        if (sFixed.equals(separator)) {
            minSeps.add(sFixed);
            return;
        }

        XBitSet toDecide = separator.subtract(sFixed);


        int v = toDecide.nextSetBit(0);
        XBitSet rest = bSide.subtract(g.neighborSet[v]);
        XBitSet nb = g.neighborSet[v].subtract(separator);
        nb.andNot(aSide);
        XBitSet separator1 = separator.removeBit(v).unionWith(nb);
        XBitSet sFixed1 = sFixed.unionWith(nb.intersectWith(aExcluded));
        if (constrainer.isClique(sFixed1)) {
            generateFrom(a, aSide.addBit(v), rest,
                    separator1, sFixed1, aExcluded, indent + " ");
        }
        if (constrainer.isClique(sFixed.addBit(v))) {
            branch(a, aSide, bSide, separator, sFixed.addBit(v), aExcluded, indent + " ");
        }
    }

}

