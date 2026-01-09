package io.github.twalgor.common;

import java.util.Arrays;

class Bag {
    public XBitSet vertices;
    public Bag[] neighborBags;

    Bag(final XBitSet vertices) {
        this.vertices = vertices;
        neighborBags = new Bag[0];
    }

    public static void validateTD(final Iterable<Bag> tdBags, final Graph g) {
        assert union(tdBags).equals(g.all) : union(tdBags);
        final Graph toCover = g.copy();
        for (final Bag bag : tdBags) {
            for (int v = bag.vertices.nextSetBit(0); v >= 0;
                 v = bag.vertices.nextSetBit(v + 1)) {
                toCover.neighborSet[v].andNot(bag.vertices);
            }
        }
        for (int v = 0; v < g.n; v++) {
            assert toCover.neighborSet[v].isEmpty() : v + ":" + toCover.neighborSet[v];
        }
        for (final Bag aBag : tdBags) {
            aBag.assertConnectivity(null, new XBitSet(g.n));
            break;
        }

    }

    private static XBitSet union(final Iterable<? extends Bag> bags) {
        final XBitSet result = new XBitSet();
        for (final Bag bag : bags) {
            result.or(bag.vertices);
        }
        return result;
    }


    public void addNeighbor(final Bag bag) {
        neighborBags = Arrays.copyOf(neighborBags, neighborBags.length + 1);
        neighborBags[neighborBags.length - 1] = bag;
    }


    private void assertConnectivity(final Bag parent, final XBitSet visited) {
        assert parent == null || !vertices.intersects(visited.subtract(parent.vertices)) : "parent:" + parent.vertices +
                ", this:" + vertices + ", visited: " + visited;
        visited.or(vertices);
        for (final Bag bag1 : neighborBags) {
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
