package io.github.twalgor.safesep;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.XBitSet;

public class RootedMinorGreedy {

    private final Graph g;
    private final XBitSet root;
    private final int nr;

    public RootedMinorGreedy(final Graph g, final XBitSet root) {
        this.g = g;
        this.root = root;
        nr = root.cardinality();
    }

    private static int minDeg(final Graph h, final XBitSet vs) {
        int min = -1;
        for (int v = vs.nextSetBit(0); v >= 0; v = vs.nextSetBit(v + 1)) {
            final int deg = h.neighborSet[v].cardinality();
            if (min == -1 || deg < min) {
                min = deg;
            }
        }
        return min;
    }

    public Minor contract() {
        Minor minor = new Minor(g);
        while (minor.m > nr) {
            final Graph h = minor.getGraph();
            final XBitSet root1 = root.convert(minor.map);
            Minor best = null;
            int maxMinBest = 0;
            for (int v = root1.nextSetBit(0); v >= 0; v = root1.nextSetBit(v + 1)) {
                final XBitSet nb = h.neighborSet[v].subtract(root1);
                for (int w = nb.nextSetBit(0); w >= 0; w = nb.nextSetBit(w + 1)) {
                    final Minor minor1 = minor.contract(v, w);
                    final int mm = minDeg(minor1.getGraph(), root.convert(minor1.map));
                    if (best == null || mm > maxMinBest) {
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