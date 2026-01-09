package io.github.twalgor.common;

import java.util.Arrays;

public class Minor {
    public final Graph g;
    public final int m;
    public final XBitSet[] components;
    private final int[] invMap;
    public int[] map;
    private Graph h;

    public Minor(Graph g) {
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

    public Minor(Graph g, XBitSet[] components) {
        this.g = g;
        this.components = components;
        m = components.length;
        invMap = new int[m];
        map = new int[g.n];
        Arrays.fill(map, -1); // some vertices of g may not belong to any component
        for (int i = 0; i < m; i++) {
            invMap[i] = components[i].nextSetBit(0);
            for (int v = components[i].nextSetBit(0); 0 <= v;
                 v = components[i].nextSetBit(v + 1)) {
                map[v] = i;
            }
        }
//    verify(true);
        h = toGraph();
    }

    public Minor contract(int i, int j) {
        if (i > j) {
            return contract(j, i);
        }
        XBitSet union = components[i].unionWith(components[j]);
        XBitSet[] compos = new XBitSet[m - 1];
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
        if (null == this.h) {
            h = toGraph();
        }
        return h;
    }

    public Minor composeWith(Minor mm) {
        XBitSet[] components = new XBitSet[m];
        for (int i = 0; i < m; i++) {
            components[i] = new XBitSet(mm.g.n);
            XBitSet c = this.components[i];
            for (int v = c.nextSetBit(0); 0 <= v; v = c.nextSetBit(v + 1)) {
                components[i].or(mm.components[v]);
            }
        }
        return new Minor(mm.g, components);
    }

    public Minor rebase(Minor minor) {
        XBitSet[] components1 = new XBitSet[m];
        for (int i = 0; i < m; i++) {
            components1[i] = new XBitSet();
            for (int j = 0; j < minor.m; j++) {
                XBitSet compo = minor.components[j];
                if (compo.intersects(components[i])) {
                    components1[i].set(j);
                }
            }
        }
        return new Minor(minor.getGraph(), components1);
    }

    private Graph contractionOf(Graph g) {
        Graph h = new Graph(m);
        for (int i = 0; i < m; i++) {
            // this g is given by the arg
            XBitSet nb = g.neighborSet(components[i]).convert(map);
            nb.clear(i);
            h.setNeighbors(i, nb);
        }
        for (int v = 0; v < h.n; v++) {
            XBitSet nb = h.neighborSet[v];
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                if (!h.neighborSet[w].get(v)) {
                    System.out.println(map[108]);
                    System.out.println(components[map[108]]);
                    System.out.println("v = " + v + " " + components[v]);
                    for (int x : components[v].toArray()) {
                        System.out.println("  " + x + " " + g.neighborSet[x]);
                    }
                    System.out.println(" " + g.neighborSet(components[v]));
                    System.out.println(" " + g.neighborSet(components[v]).convert(map));

                    System.out.println("w = " + w + " " + components[w]);
                    for (int x : components[w].toArray()) {
                        System.out.println("  " + x + " " + g.neighborSet[x]);
                    }
                    System.out.println(" " + g.neighborSet(components[w]));
                    System.out.println(" " + g.neighborSet(components[w]).convert(map));

                }
            }
        }
        return h;
    }

    private Graph toGraph() {
        return contractionOf(g);
    }


    public String toString() {
        String s = "m = " + m + ", e = " + toGraph().numberOfEdges();
        return s + "\n" + count();
    }

    private String count() {
        StringBuilder sb = new StringBuilder();
        int[] count = new int[g.n];
        for (int i = 0; i < m; i++) {
            count[components[i].cardinality()]++;
        }
        for (int c = 0; c < g.n; c++) {
            if (0 < count[c]) {
                sb.append("(").append(c).append(")").append(count[c]).append(" ");
            }
        }
        return sb.toString();
    }


    @Override
    public int hashCode() {
        int c = 0;
        for (XBitSet compo : components) {
            c += compo.hashCode();
        }
        return c;
    }

    @Override
    public boolean equals(Object x) {
        Minor minor = (Minor) x;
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

