package io.github.twalgor.common;

import java.util.Arrays;

public class Subgraph {
    public final int[] conv;
    public final int[] inv;
    public final Graph h;

    public Subgraph(Graph g, XBitSet vertices) {

        conv = new int[g.n];
        inv = new int[vertices.cardinality()];
        Arrays.fill(conv, -1);
        int w = 0;
        for (int v = vertices.nextSetBit(0); 0 <= v; v = vertices.nextSetBit(v + 1)) {
            inv[w] = v;
            conv[v] = w;
            w++;
        }

        h = new Graph(w);
        h.inheritEdges(g, conv, inv);
    }

}
