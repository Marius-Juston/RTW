package io.github.twalgor.acsd;

import io.github.twalgor.common.Chordal;
import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;
import io.github.twalgor.greedy.MCS_M;
import io.github.twalgor.greedy.MMAF;
import io.github.twalgor.greedy.MMD;

import java.util.*;

public class ACSDecomposition {
    private final Graph g;
    private final MTAlg mtAlg;
    public Set<XBitSet> acAtoms;

    public ACSDecomposition(final Graph g) {
        this(g, MTAlg.mmaf);
    }

    private ACSDecomposition(final Graph g, final MTAlg mtAlg) {
        this.g = g;
        this.mtAlg = mtAlg;
    }

    private static boolean almostClique(final XBitSet sep, final Graph h) {
        for (int v = sep.nextSetBit(0); v >= 0; v = sep.nextSetBit(v + 1)) {
            if (h.isClique(sep.removeBit(v))) {
                return true;
            }
        }
        return false;
    }

    private Set<XBitSet> candidateSeps() {
        final Graph t = g.copy();
        switch (mtAlg) {
            case mcs:
                final MCS_M mcs = new MCS_M(t);
                mcs.triangulate();
                break;
            case mmaf:
                final MMAF mmaf = new MMAF(t);
                mmaf.triangulate();
                break;
            case mmd:
                final MMD mmd = new MMD(t);
                mmd.triangulate();
                break;

        }
        final Chordal chordal = new Chordal(t);
        return chordal.minimalSeparators();
    }

    public void decomposeByACS() {
        Set<XBitSet> remainingSeps = candidateSeps();
        Graph h = g.copy();

        Collection<XBitSet> filledSeps = new ArrayList<>();

        boolean going = true;
        while (going) {
            going = false;
            final Set<XBitSet> rem = new HashSet<>();
            for (final XBitSet sep : remainingSeps) {
                if (almostClique(sep, g)) {
                    h.fill(sep);
                    filledSeps.add(sep);
                    going = true;
                } else {
                    rem.add(sep);
                }
            }
            remainingSeps = rem;
        }

        acAtoms = new HashSet<>();
        final Collection<XBitSet> cliqueSeparateds = new HashSet<>();
        for (final XBitSet sep : filledSeps) {
            assert h.isClique(sep);
            final Collection<XBitSet> components = h.separatedComponents(sep);
            cliqueSeparateds.addAll(components);
        }
        cliqueSeparateds.add(h.all);

        final XBitSet[] csa = new XBitSet[cliqueSeparateds.size()];
        cliqueSeparateds.toArray(csa);
        Arrays.sort(csa, XBitSet.cardinalityComparator);

        final XBitSet remaining = (XBitSet) h.all.clone();
        for (final XBitSet compo : csa) {
            final XBitSet rCompo = compo.intersectWith(remaining);
            if (!rCompo.isEmpty()) {
                final XBitSet sep = h.neighborSet(compo);
                assert h.isClique(sep) : compo + ":" + sep;
                if (sep.isSubset(remaining)) {
                    acAtoms.add(rCompo.unionWith(sep));
                }
            }
            remaining.andNot(rCompo);
        }
    }

    public enum MTAlg {mcs, mmd, mmaf}
}
