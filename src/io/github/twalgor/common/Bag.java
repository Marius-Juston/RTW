package io.github.twalgor.common;

import java.util.Arrays;

class Bag {
    public XBitSet vertices;
    public Bag[] neighborBags;

    Bag(XBitSet vertices) {
        this.vertices = vertices;
        neighborBags = new Bag[0];
    }

    public static void validateTD(Iterable<Bag> tdBags, Graph g) {
        Graph toCover = g.copy();
        for (Bag bag : tdBags) {
            for (int v = bag.vertices.nextSetBit(0); 0 <= v;
                 v = bag.vertices.nextSetBit(v + 1)) {
                toCover.neighborSet[v].andNot(bag.vertices);
            }
        }
        for (Bag aBag : tdBags) {
            aBag.assertConnectivity(null, new XBitSet(g.n));
            break;
        }

    }


    public void addNeighbor(Bag bag) {
        neighborBags = Arrays.copyOf(neighborBags, neighborBags.length + 1);
        neighborBags[neighborBags.length - 1] = bag;
    }


    private void assertConnectivity(Bag parent, XBitSet visited) {
        visited.or(vertices);
        for (Bag bag1 : neighborBags) {
            if (bag1 == parent) {
                continue;
            }
            bag1.assertConnectivity(this, visited);
        }
    }

    @Override
    public String toString() {
        return vertices.toString();
    }


}
