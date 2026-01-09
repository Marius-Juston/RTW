package io.github.twalgor.common;

import java.util.Arrays;

public class Minor {
    public final Graph g;
    public final int m;
    public final XBitSet[] components;
    private final int[] invMap;
    public int[] map;
    private Graph h;

    public Minor(final Graph g) {
        this.g = g;
        m = g.n;
        components = new XBitSet[g.n];
        map = new int[g.n];
        invMap = new int[g.n];
        for (int i = 0; i < g.n; i++) {
            components[i] = new XBitSet(new int[]{i});
            map[i] = i;
            invMap[i] = i;
        }
        h = g;
    }

    public Minor(final Graph g, final XBitSet[] components) {
        this.g = g;
        this.components = components;
        m = components.length;
        assert pairwiseDisjoint(components);
        invMap = new int[m];
        map = new int[g.n];
        Arrays.fill(map, -1); // some vertices of g may not belong to any component
        for (int i = 0; i < m; i++) {
            assert g.isConnected(components[i]) : i;
            invMap[i] = components[i].nextSetBit(0);
            for (int v = components[i].nextSetBit(0); v >= 0;
                 v = components[i].nextSetBit(v + 1)) {
                map[v] = i;
            }
        }
//    verify(true);
        h = toGraph();
    }

    private static boolean pairwiseDisjoint(final XBitSet[] sets) {
        final XBitSet union = new XBitSet();
        for (final XBitSet set : sets) {
            if (set.intersects(union)) {
                return false;
            }
            union.or(set);
        }
        return true;
    }

    public Minor contract(final int i, final int j) {
        if (i > j) {
            return contract(j, i);
        }
        final XBitSet union = components[i].unionWith(components[j]);
        final XBitSet[] compos = new XBitSet[m - 1];
        for (int h = 0; h < m - 1; h++) {
            if (h == i) {
                compos[h] = union;
            } else if (h < j) {
                compos[h] = components[h];
            } else {
                compos[h] = components[h + 1];
            }
        }
        return new Minor(g, compos);
    }

    public Graph getGraph() {
        if (h == null) {
            h = toGraph();
        }
        return h;
    }

    public Minor composeWith(final Minor mm) {
        assert g.n == mm.m;
        final XBitSet[] components = new XBitSet[m];
        for (int i = 0; i < m; i++) {
            components[i] = new XBitSet(mm.g.n);
            final XBitSet c = this.components[i];
            assert g.isConnected(c);
            for (int v = c.nextSetBit(0); v >= 0; v = c.nextSetBit(v + 1)) {
                assert mm.g.isConnected(mm.components[v]);
                components[i].or(mm.components[v]);
            }
            assert mm.g.isConnected(components[i]);
        }
        return new Minor(mm.g, components);
    }

    public Minor rebase(final Minor minor) {
        final XBitSet[] components1 = new XBitSet[m];
        for (int i = 0; i < m; i++) {
            components1[i] = new XBitSet();
            for (int j = 0; j < minor.m; j++) {
                final XBitSet compo = minor.components[j];
                if (compo.intersects(components[i])) {
                    assert compo.isSubset(components[i]);
                    components1[i].set(j);
                }
            }
        }
        return new Minor(minor.getGraph(), components1);
    }

    private Graph contractionOf(final Graph g) {
        final Graph h = new Graph(m);
        for (int i = 0; i < m; i++) {
            // this g is given by the arg
            final XBitSet nb = g.neighborSet(components[i]).convert(map);
            assert nb.length() <= m;
            nb.clear(i);
            h.setNeighbors(i, nb);
        }
        for (int v = 0; v < h.n; v++) {
            final XBitSet nb = h.neighborSet[v];
            for (int w = nb.nextSetBit(0); w >= 0; w = nb.nextSetBit(w + 1)) {
                if (!h.neighborSet[w].get(v)) {
                    System.out.println(map[108]);
                    System.out.println(components[map[108]]);
                    System.out.println("v = " + v + " " + components[v]);
                    for (final int x : components[v].toArray()) {
                        System.out.println("  " + x + " " + g.neighborSet[x]);
                    }
                    System.out.println(" " + g.neighborSet(components[v]));
                    System.out.println(" " + g.neighborSet(components[v]).convert(map));

                    System.out.println("w = " + w + " " + components[w]);
                    for (final int x : components[w].toArray()) {
                        System.out.println("  " + x + " " + g.neighborSet[x]);
                    }
                    System.out.println(" " + g.neighborSet(components[w]));
                    System.out.println(" " + g.neighborSet(components[w]).convert(map));

                }
                assert h.neighborSet[w].get(v) : v + ":" + w;
            }
        }
        return h;
    }

    private Graph toGraph() {
        return contractionOf(g);
    }


    public boolean isAnUncontractionOf(final Minor minor) {
        for (int v = 0; v < m; v++) {
            for (int w = components[v].nextSetBit(0); w >= 0; w = components[v].nextSetBit(w + 1)) {
                if (minor.map[w] != minor.map[invMap[v]]) {
                    return false;
                }
            }
        }
        return true;
    }


    public String toString() {
        final String s = "m = " + m + ", e = " + toGraph().numberOfEdges();
        return s + "\n" + count();
    }

    private String count() {
        final StringBuilder sb = new StringBuilder();
        final int[] count = new int[g.n];
        for (int i = 0; i < m; i++) {
            count[components[i].cardinality()]++;
        }
        for (int c = 0; c < g.n; c++) {
            if (count[c] > 0) {
                sb.append("(").append(c).append(")").append(count[c]).append(" ");
            }
        }
        return sb.toString();
    }


    @Override
    public int hashCode() {
        int c = 0;
        for (final XBitSet compo : components) {
            c += compo.hashCode();
        }
        return c;
    }

    @Override
    public boolean equals(final Object x) {
        final Minor minor = (Minor) x;
        if (g != minor.g) {
            return false;
        }
        if (components.length != minor.components.length) {
            return false;
        }
        for (int i = 0; i < components.length; i++) {
            if (!components[i].equals(minor.components[i])) {
                return false;
            }
        }
        return true;
    }

}

