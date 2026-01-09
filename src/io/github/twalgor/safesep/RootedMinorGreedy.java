package io.github.twalgor.safesep;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.XBitSet;

public class RootedMinorGreedy {

    private final Graph g;
    private final XBitSet root;
    private final int nr;

    public RootedMinorGreedy(Graph g, XBitSet root) {
        this.g = g;
        this.root = root;
        nr = root.cardinality();
    }

    private static int minDeg(Graph h, XBitSet vs) {
        int min = -1;
        for (int v = vs.nextSetBit(0); 0 <= v; v = vs.nextSetBit(v + 1)) {
            int deg = h.neighborSet[v].cardinality();
            if (-1 == min || deg < min) {
                min = deg;
            }
        }
        return min;
    }

    public Minor contract() {
        Minor minor = new Minor(g);
        while (minor.m > nr) {
            Graph h = minor.getGraph();
            XBitSet root1 = root.convert(minor.map);
            Minor best = null;
            int maxMinBest = 0;
            for (int v = root1.nextSetBit(0); 0 <= v; v = root1.nextSetBit(v + 1)) {
                XBitSet nb = h.neighborSet[v].subtract(root1);
                for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                    Minor minor1 = minor.contract(v, w);
                    int mm = minDeg(minor1.getGraph(), root.convert(minor1.map));
                    if (null == best || mm > maxMinBest) {
                        best = minor1;
                        maxMinBest = mm;
                    }
                }
            }
            minor = best;
        }
        return minor;
    }

}