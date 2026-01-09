package io.github.twalgor.common;

import java.util.*;

public class LocalGraph {
    public final int[] conv;
    public final int[] inv;
    public final Graph h;

    public LocalGraph(Graph g, XBitSet vertices) {
        this(g, vertices, null);
    }

    private LocalGraph(Graph g, XBitSet vertices, Iterable<XBitSet> givenCliques) {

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


        Collection<XBitSet> cliques = new ArrayList<>();
        Map<XBitSet, XBitSet> cliqueMap = new HashMap<>();

        if (null != givenCliques) {
            for (XBitSet givenClique : givenCliques) {
                XBitSet clique = givenClique.convert(conv);
                cliques.add(clique);
                h.fill(clique);
            }
        } else {
            Iterable<XBitSet> components = g.separatedComponents(vertices);

            for (XBitSet compo : components) {
                XBitSet nb = g.neighborSet(compo);
                XBitSet clique = nb.convert(conv);
                h.fill(clique);
                cliques.add(clique);
                cliqueMap.put(clique, compo);
            }
        }
    }
}
