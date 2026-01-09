package io.github.twalgor.common;

import java.util.*;

public class LocalGraph {
    public final int[] conv;
    public final int[] inv;
    public final Graph h;

    public LocalGraph(final Graph g, final XBitSet vertices) {
        this(g, vertices, null);
    }

    private LocalGraph(final Graph g, final XBitSet vertices, final Iterable<XBitSet> givenCliques) {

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


        Collection<XBitSet> cliques = new ArrayList<>();
        Map<XBitSet, XBitSet> cliqueMap = new HashMap<>();

        if (givenCliques != null) {
            for (final XBitSet givenClique : givenCliques) {
                final XBitSet clique = givenClique.convert(conv);
                cliques.add(clique);
                h.fill(clique);
            }
        } else {
            final Iterable<XBitSet> components = g.separatedComponents(vertices);

            for (final XBitSet compo : components) {
                final XBitSet nb = g.neighborSet(compo);
                final XBitSet clique = nb.convert(conv);
                h.fill(clique);
                cliques.add(clique);
                cliqueMap.put(clique, compo);
            }
        }
    }
}
