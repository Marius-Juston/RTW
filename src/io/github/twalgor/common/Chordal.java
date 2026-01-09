package io.github.twalgor.common;

import java.util.HashSet;
import java.util.Set;

public class Chordal {
    private final Graph g;
    public int[] ord;
    private Set<XBitSet> minSeps;
    private Set<XBitSet> maxCliques;


    public Chordal(Graph g) {
        this.g = g;
    }

    public static TreeDecomposition chordalToTD(Graph g) {
        Chordal chordal = new Chordal(g);
        Set<Bag> ct = chordal.cliqueTree();
        return chordal.toTD(ct);
    }

    private static int recurseTD(Bag bag, Bag parent, TreeDecomposition td) {
        int r = td.addBag(bag.vertices.toArray());
        if (bag.vertices.cardinality() > td.width + 1) {
            td.width = bag.vertices.cardinality() - 1;
        }
        for (Bag bag1 : bag.neighborBags) {
            if (bag1 == parent) {
                continue;
            }
            int b = recurseTD(bag1, bag, td);
            td.addEdge(r, b);
        }
        return r;
    }

    public Set<XBitSet> maximalCliques() {
        order();
        return maxCliques;
    }

    public Set<XBitSet> minimalSeparators() {
        order();
        return minSeps;
    }

    public void order() {
        ord = new int[g.n];
        XBitSet[] set = new XBitSet[g.n + 1];
        XBitSet[] nb = new XBitSet[g.n];
        XBitSet[] nbOrd = new XBitSet[g.n];
        set[0] = (XBitSet) g.all.clone();
        for (int i = 1; i <= g.n; i++) {
            set[i] = new XBitSet(g.n);
        }
        for (int v = 0; v < g.n; v++) {
            nb[v] = new XBitSet(g.n);
        }

        maxCliques = new HashSet<>();
        minSeps = new HashSet<>();
        int j = 0;
        XBitSet remaining = (XBitSet) g.all.clone();
        for (int i = g.n - 1; 0 <= i; i--) {
            int v = set[j].nextSetBit(0);
            ord[i] = v;
            nbOrd[i] = nb[v];
            if (i < g.n - 1 && nbOrd[i + 1].cardinality() >= nbOrd[i].cardinality()) {
                maxCliques.add(nbOrd[i + 1].addBit(i + 1).convert(ord));
                minSeps.add(nbOrd[i].convert(ord));
            }

            remaining.clear(v);
            set[nb[v].cardinality()].clear(v);
            XBitSet nbv = g.neighborSet[v].intersectWith(remaining);
            for (int w = nbv.nextSetBit(0); 0 <= w; w = nbv.nextSetBit(w + 1)) {
                set[nb[w].cardinality()].clear(w);
                nb[w].set(i);
                set[nb[w].cardinality()].set(w);
            }
            j++;
            while (0 <= j && set[j].isEmpty()) {
                j--;
            }
        }
        maxCliques.add(nbOrd[0].addBit(0).convert(ord));
    }

    private Set<Bag> cliqueTree() {
        int[] ord = new int[g.n];
        XBitSet[] set = new XBitSet[g.n + 1];
        XBitSet[] nb = new XBitSet[g.n];
        XBitSet[] nbOrd = new XBitSet[g.n];
        set[0] = (XBitSet) g.all.clone();
        for (int i = 1; i <= g.n; i++) {
            set[i] = new XBitSet(g.n);
        }
        for (int v = 0; v < g.n; v++) {
            nb[v] = new XBitSet(g.n);
        }

        Bag[] bagAt = new Bag[g.n];
        XBitSet bagGenerators = new XBitSet(g.n);
        int j = 0;
        XBitSet remaining = (XBitSet) g.all.clone();
        int i1 = -1;
        for (int i = g.n - 1; 0 <= i; i--) {
            int v = set[j].nextSetBit(0);
            ord[i] = v;
            nbOrd[i] = nb[v];
            if (i < g.n - 1 && nbOrd[i + 1].cardinality() >= nbOrd[i].cardinality()) {
                bagGenerators.set(i + 1);
                bagAt[i + 1] = new Bag(nbOrd[i + 1].addBit(i + 1));
                if (0 <= i1) {
                    for (int h = bagGenerators.nextSetBit(i + 2); 0 <= h;
                         h = bagGenerators.nextSetBit(h + 1)) {
                        if (nbOrd[i1].isSubset(nbOrd[h].addBit(h))) {
                            bagAt[i + 1].addNeighbor(bagAt[h]);
                            bagAt[h].addNeighbor(bagAt[i + 1]);
                            break;
                        }
                    }
                }
                i1 = i;
            }

            remaining.clear(v);
            set[nb[v].cardinality()].clear(v);
            XBitSet nbv = g.neighborSet[v].intersectWith(remaining);
            for (int w = nbv.nextSetBit(0); 0 <= w; w = nbv.nextSetBit(w + 1)) {
                set[nb[w].cardinality()].clear(w);
                nb[w].set(i);
                set[nb[w].cardinality()].set(w);
            }
            j++;
            while (0 <= j && set[j].isEmpty()) {
                j--;
            }
        }
        bagGenerators.set(0);
        bagAt[0] = new Bag(nbOrd[0].addBit(0));
        if (0 <= i1) {
            for (int h = bagGenerators.nextSetBit(1); 0 <= h;
                 h = bagGenerators.nextSetBit(h + 1)) {
                if (nbOrd[i1].isSubset(nbOrd[h].addBit(h))) {
                    bagAt[0].addNeighbor(bagAt[h]);
                    bagAt[h].addNeighbor(bagAt[0]);
                    break;
                }
            }
        }

        verifyOrder(ord);

        Set<Bag> bags = new HashSet<>();
        for (int i = bagGenerators.nextSetBit(0); 0 <= i;
             i = bagGenerators.nextSetBit(i + 1)) {
            bagAt[i].vertices = bagAt[i].vertices.convert(ord);
            bags.add(bagAt[i]);
        }

        Bag.validateTD(bags, g);
        return bags;
    }

    private void verifyOrder(int[] ord) {
        XBitSet remaining = (XBitSet) g.all.clone();
        for (int i = 0; i < g.n; i++) {

            remaining.clear(ord[i]);
        }
    }

    private TreeDecomposition toTD(Iterable<? extends Bag> bags) {
        TreeDecomposition td = new TreeDecomposition(0, 0, g);
        for (Bag bag : bags) {
            recurseTD(bag, null, td);
            return td;
        }

        return null;
    }

}
