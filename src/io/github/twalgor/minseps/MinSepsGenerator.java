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


    public MinSepsGenerator(Graph g, int k) {
        this(g, k, Integer.MAX_VALUE);
    }

    private MinSepsGenerator(Graph g, int k, int maxOnGenerated) {
        this.g = g;
        this.k = k;
        this.maxOnGenerated = maxOnGenerated;
    }


    public void generate() {
        minSeps = new HashSet<>();
        Integer[] vertices = new Integer[g.n];
        for (int i = 0; i < g.n; i++) {
            vertices[i] = i;
        }

        Arrays.sort(vertices, new NeighborSizeComparator());

        XBitSet aExcluded = new XBitSet(g.n);
        for (int a : vertices) {
            XBitSet aSide = new XBitSet(new int[]{a});
            XBitSet bSide = g.all.subtract(g.neighborSet[a]);
            bSide.clear(a);
            XBitSet sFixed = g.neighborSet[a].intersectWith(aExcluded);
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
        if (minSeps.size() > maxOnGenerated) {
            return;
        }

        int nA = aSide.cardinality();
        int nS = separator.cardinality();
        if (nS <= k && nA > (g.n - nS) / 2
                || nS > k && nA + (nS - k) > (g.n - k) / 2) {
            return;
        }


        if (separator.cardinality() <= k) {
            minSeps.add(separator);
            if (minSeps.size() > maxOnGenerated) {
                return;
            }
        }

        if (sFixed.cardinality() == k) {
            return;
        }

        XBitSet toDecide = separator.subtract(sFixed);


        if (toDecide.isEmpty()) {
            return;
        }


        if (sterile(aSide, bSide, separator, sFixed)) {
            return;
        }

        int v = largestNeighborhoodVertex(toDecide, bSide);

        XBitSet rest = bSide.subtract(g.neighborSet[v]);
        XBitSet nb = g.neighborSet[v].subtract(separator);
        nb.andNot(aSide);
        XBitSet separator1 = separator.removeBit(v).unionWith(nb);
        XBitSet sFixed1 = sFixed.unionWith(nb.intersectWith(aExcluded));

        if (sFixed1.cardinality() <= k) {
            generateFrom(a, aSide.addBit(v), rest,
                    separator1, sFixed1, aExcluded, indent + " ");
        }
        if (sFixed.cardinality() < k) {
            branch(a, aSide, bSide, separator, sFixed.addBit(v), aExcluded, indent + " ");
        }
    }

    private int largestNeighborhoodVertex(XBitSet toDecide, XBitSet bSide) {
        int vLargest = toDecide.nextSetBit(0);

        int sLargest = g.neighborSet[vLargest].intersectWith(bSide).cardinality();
        for (int v = toDecide.nextSetBit(vLargest); 0 <= v; v = toDecide.nextSetBit(v + 1)) {
            int sN = g.neighborSet[v].intersectWith(bSide).cardinality();
            if (sN > sLargest) {
                vLargest = v;
                sLargest = sN;
            }
        }
        return vLargest;
    }

    private boolean sterile(XBitSet aSide, XBitSet bSide, XBitSet separator, XBitSet sFixed) {
        int nA = aSide.cardinality();
        int nB = bSide.cardinality();
        int nS = separator.cardinality();
        int nF = sFixed.cardinality();
        int nR = nS - nF;


        XBitSet toDecide = separator.subtract(sFixed);

        if (nS > k) {
            if (nA + (nS - k) > (g.n - k) / 2) {
                return true;
            }
            // nA + nS + want - k > (g.n - k) / invAlpha
            int want = (g.n - k) / 2 - nA - nS + k + 1;

            if (want * (nS - nF) > nB * (nS - k)) {
                return false;
            }

//      if (true) {
//        return false;
//      }
            // sterility check with vertex disjoint paths(with hanging trees)
            XBitSet rest = (XBitSet) bSide.clone();
            XBitSet[] treeNeighbors = new XBitSet[nR];

            {
                int i = 0;
                for (int v = toDecide.nextSetBit(0);
                     0 <= v; v = toDecide.nextSetBit(v + 1)) {
                    treeNeighbors[i] =
                            g.neighborSet[v].intersectWith(rest);
                    i++;
                }
            }
            int taken = 0;
            int nSurviving = nR;
            int depth = 0;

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
                        int w = treeNeighbors[i].nextSetBit(0);
                        treeNeighbors[i].clear(w);
                        taken++;
                        treeNeighbors[i].or(g.neighborSet[w].intersectWith(rest));
                        rest.clear(w);
                        treeNeighbors[j] = treeNeighbors[i];
                        j++;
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
        public int compare(Integer v, Integer w) {
            int c = g.neighborSet[w].cardinality() -
                    g.neighborSet[v].cardinality();
            if (0 != c) return c;
            return v - w;
        }
    }
}

