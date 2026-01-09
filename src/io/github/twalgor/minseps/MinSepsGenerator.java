package io.github.twalgor.minseps;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;

import java.io.Serializable;
import java.util.*;

public class MinSepsGenerator {
    private final Graph g;
    private final int k;
    private final int maxOnGenerated;
    public Set<XBitSet> minSeps;


    public MinSepsGenerator(final Graph g, final int k) {
        this(g, k, Integer.MAX_VALUE);
    }

    private MinSepsGenerator(final Graph g, final int k, final int maxOnGenerated) {
        this.g = g;
        this.k = k;
        this.maxOnGenerated = maxOnGenerated;
    }


    public void generate() {
        minSeps = new HashSet<>();
        final Integer[] vertices = new Integer[g.n];
        for (int i = 0; i < g.n; i++) {
            vertices[i] = i;
        }

        Arrays.sort(vertices, new NeighborSizeComparator());

        XBitSet aExcluded = new XBitSet(g.n);
        for (final int a : vertices) {
            final XBitSet aSide = new XBitSet(new int[]{a});
            final XBitSet bSide = g.all.subtract(g.neighborSet[a]);
            bSide.clear(a);
            final XBitSet sFixed = g.neighborSet[a].intersectWith(aExcluded);
            if (sFixed.cardinality() > k) {
                continue;
            }
            generateFrom(a, aSide, bSide, g.neighborSet[a],
                    sFixed, aExcluded, "");
            if (minSeps.size() > maxOnGenerated) {
                return;
            }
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
        if (minSeps.size() > maxOnGenerated) {
            return;
        }

        final int nA = aSide.cardinality();
        final int nS = separator.cardinality();
        if (nS <= k && nA > (g.n - nS) / 2
                || nS > k && nA + (nS - k) > (g.n - k) / 2) {
            return;
        }

        assert sFixed.isSubset(separator);
        assert sFixed.cardinality() <= k;
        assert g.neighborSet(aSide).equals(separator);
        assert g.neighborSet(bSide).equals(separator);
        if (separator.cardinality() <= k) {
            minSeps.add(separator);
            if (minSeps.size() > maxOnGenerated) {
                return;
            }
        }

        if (sFixed.cardinality() == k) {
            return;
        }

        final XBitSet toDecide = separator.subtract(sFixed);
        assert !toDecide.intersects(aExcluded);

        if (toDecide.isEmpty()) {
            return;
        }


        if (sterile(aSide, bSide, separator, sFixed)) {
            return;
        }

        final int v = largestNeighborhoodVertex(toDecide, bSide);

        final XBitSet rest = bSide.subtract(g.neighborSet[v]);
        final XBitSet nb = g.neighborSet[v].subtract(separator);
        nb.andNot(aSide);
        final XBitSet separator1 = separator.removeBit(v).unionWith(nb);
        final XBitSet sFixed1 = sFixed.unionWith(nb.intersectWith(aExcluded));

        if (sFixed1.cardinality() <= k) {
            generateFrom(a, aSide.addBit(v), rest,
                    separator1, sFixed1, aExcluded, indent + " ");
        }
        if (sFixed.cardinality() < k) {
            branch(a, aSide, bSide, separator, sFixed.addBit(v), aExcluded, indent + " ");
        }
    }

    private int largestNeighborhoodVertex(final XBitSet toDecide, final XBitSet bSide) {
        int vLargest = toDecide.nextSetBit(0);
        assert vLargest >= 0;
        int sLargest = g.neighborSet[vLargest].intersectWith(bSide).cardinality();
        for (int v = toDecide.nextSetBit(vLargest); v >= 0; v = toDecide.nextSetBit(v + 1)) {
            final int sN = g.neighborSet[v].intersectWith(bSide).cardinality();
            if (sN > sLargest) {
                vLargest = v;
                sLargest = sN;
            }
        }
        return vLargest;
    }

    private boolean sterile(final XBitSet aSide, final XBitSet bSide, final XBitSet separator, final XBitSet sFixed) {
        final int nA = aSide.cardinality();
        final int nB = bSide.cardinality();
        final int nS = separator.cardinality();
        final int nF = sFixed.cardinality();
        final int nR = nS - nF;
        assert nR > 0;

        final XBitSet toDecide = separator.subtract(sFixed);

        if (nS > k) {
            if (nA + (nS - k) > (g.n - k) / 2) {
                return true;
            }
            // nA + nS + want - k > (g.n - k) / invAlpha
            final int want = (g.n - k) / 2 - nA - nS + k + 1;

            if (want * (nS - nF) > nB * (nS - k)) {
                return false;
            }

//      if (true) {
//        return false;
//      }
            // sterility check with vertex disjoint paths(with hanging trees)
            final XBitSet rest = (XBitSet) bSide.clone();
            final XBitSet[] treeNeighbors = new XBitSet[nR];

            {
                int i = 0;
                for (int v = toDecide.nextSetBit(0);
                     v >= 0; v = toDecide.nextSetBit(v + 1)) {
                    treeNeighbors[i++] =
                            g.neighborSet[v].intersectWith(rest);
                }
            }
            int taken = 0;
            int nSurviving = nR;
            int depth = 0;
            assert k > nF;
            while (true) {
                for (int i = 0; i < nSurviving; i++) {
                    treeNeighbors[i].and(rest);
                }
                Arrays.sort(treeNeighbors, 0, nSurviving,
                        XBitSet.cardinalityComparator);
                if (taken - depth * (k - nF) +
                        treeNeighbors[nSurviving - (k - nF) - 1].cardinality()
                        >= want) {
                    return true;
                }
                int j = 0;
                for (int i = 0; i < nSurviving; i++) {
                    treeNeighbors[i].and(rest);
                    if (!treeNeighbors[i].isEmpty()) {
                        final int w = treeNeighbors[i].nextSetBit(0);
                        treeNeighbors[i].clear(w);
                        taken++;
                        treeNeighbors[i].or(g.neighborSet[w].intersectWith(rest));
                        rest.clear(w);
                        treeNeighbors[j++] = treeNeighbors[i];
                    }
                }
                nSurviving = j;
                depth++;

                if (nSurviving < (k - nF)) {
                    break;
                }
                if (taken - (k - nF) * depth >= want) {
                    return true;
                }
                if (nSurviving == k - nF) {
                    break;
                }
            }
        }
        return false;
    }

    class NeighborSizeComparator implements Comparator<Integer>, Serializable {
        @Override
        public int compare(final Integer v, final Integer w) {
            final int c = g.neighborSet[w].cardinality() -
                    g.neighborSet[v].cardinality();
            if (c != 0) return c;
            return v - w;
        }
    }
}

