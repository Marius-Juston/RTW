package io.github.twalgor.common;

import java.util.Arrays;

public class Subgraph {
    public final int[] conv;
    public final int[] inv;
    public final Graph h;

    public Subgraph(final Graph g, final XBitSet vertices) {

        conv = new int[g.n];
        inv = new int[vertices.cardinality()];
        Arrays.fill(conv, -1);
        int w = 0;
        for (int v = vertices.nextSetBit(0); v >= 0; v = vertices.nextSetBit(v + 1)) {
            inv[w] = v;
            conv[v] = w++;
        }

        h = new Graph(w);
        h.inheritEdges(g, conv, inv);
    }

}
