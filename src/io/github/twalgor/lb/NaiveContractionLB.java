package io.github.twalgor.lb;

import io.github.twalgor.common.Edge;
import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Minor;
import io.github.twalgor.common.XBitSet;
import io.github.twalgor.decomposer.SemiPID;
import io.github.twalgor.minseps.MinSepsGenerator;

import java.util.HashSet;
import java.util.Set;

public class NaiveContractionLB {
    private static final int BUDGET_LB = 1000;
    private static long t0;
    private final Graph g;
    public int lb;
    public Minor obs;

    public NaiveContractionLB(final Graph g) {
        this.g = g;
        if (t0 == 0L) {
            t0 = System.currentTimeMillis();
        }
        g.edgeArray();
    }


    private static boolean isFeasible(final Graph h, final int k, final Set<XBitSet> minSeps) {
        final SemiPID spid = new SemiPID(h, k, minSeps, false);
        return spid.isFeasible();
    }

    private static int widthOf(final Graph h) {
        return SemiPID.decompose(h).width;
    }

    private static Set<XBitSet> minSeps(final Graph h, final int k) {
        final MinSepsGenerator msg = new MinSepsGenerator(h, k);
        msg.generate();
        return msg.minSeps;
    }

    private static Set<Edge> filterEdges(final Iterable<? extends Edge> edges, final Minor minor) {
        final Set<Edge> result = new HashSet<>();
        for (final Edge e : edges) {
            if (minor.map[e.u] != minor.map[e.v]) {
                result.add(e);
            }
        }
        return result;
    }

    private static Edge bestCont(final Iterable<? extends Edge> availables, final Minor minor) {
        final Graph h = minor.getGraph();
        Edge best = null;
        EdgeValue valueBest = null;
        for (final Edge e : availables) {
            final Edge f = convertEdge(e, minor);
            final EdgeValue ev = new EdgeValue(f, h);
            ev.evaluate();
            if (valueBest == null ||
                    ev.compareTo(valueBest) < 0) {
                best = e;
                valueBest = ev;
            }
        }
        return best;
    }

    private static Edge convertEdge(final Edge e, final Minor minor) {
        return new Edge(minor.map[e.u], minor.map[e.v], minor.m);
    }

    public void lowerBound() {
        Set<Edge> availables = new HashSet<>(g.edgeList());
        final Minor[] minor = new Minor[g.n + 1];
        minor[g.n] = new Minor(g);
        Graph h = g;
        int n = g.n;
        while (n > h.minDegree() << 1) {
            final Edge e = bestCont(availables, minor[n]);
            minor[n - 1] = minor[n].contract(minor[n].map[e.u], minor[n].map[e.v]);
            availables = filterEdges(availables, minor[n - 1]);
            h = minor[n - 1].getGraph();
            n--;
        }

        lb = widthOf(h);

        while (n < g.n) {
            n++;
            h = minor[n].getGraph();
            Set<XBitSet> minSeps = minSeps(h, lb);
            if (minSeps.size() > BUDGET_LB) {
                break;
            }
            while (!isFeasible(h, lb, minSeps)) {
                lb++;
                minSeps = minSeps(h, lb);
                if (minSeps.size() > BUDGET_LB) {
                    break;
                }
            }
        }
        final MinimalObstruction mo = new MinimalObstruction(h, lb - 1);
        obs = mo.minimal().composeWith(minor[n]);
    }

    static class EdgeValue implements Comparable<EdgeValue> {
        final Edge edge;
        final Graph h;
        int nMiss1;
        int deg1;
        int nMiss2;
        int deg2;

        EdgeValue(final Edge edge, final Graph h) {
            this.edge = edge;
            this.h = h;
        }

        static int compare(final int nMiss1, final int deg1, final int nMiss2, final int deg2) {
            if (nMiss1 * deg2 == nMiss2 * deg1) {
                return deg1 - deg2;
            } else {
                return nMiss1 * deg2 - nMiss2 * deg1;
            }
        }

        static int nMissings(final int u, final int v, final Graph h) {
            int count = 0;
            final XBitSet nb = h.neighborSet[u].removeBit(v);
            for (int w = nb.nextSetBit(0); w >= 0; w = nb.nextSetBit(w + 1)) {
                count += nb.subtract(h.neighborSet[w]).cardinality() - 1;
            }
            assert count % 2 == 0;
            return count / 2;
        }

        void evaluate() {
            final int du = h.neighborSet[edge.u].cardinality();
            final int dv = h.neighborSet[edge.v].cardinality();
            final int mu = nMissings(edge.u, edge.v, h);
            final int mv = nMissings(edge.v, edge.u, h);
            if (compare(mu, du, mv, dv) < 0) {
                deg1 = du;
                nMiss1 = mu;
                deg2 = dv;
                nMiss2 = mv;
            } else {
                deg1 = dv;
                nMiss1 = mv;
                deg2 = du;
                nMiss2 = mu;
            }
        }

        @Override
        public int compareTo(final EdgeValue ev) {
            final int c = compare(nMiss1, deg1, ev.nMiss1, ev.deg1);
            if (c != 0) {
                return c;
            } else {
                return compare(nMiss2, deg2, ev.nMiss2, ev.deg2);
            }
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof EdgeValue && compareTo((EdgeValue) o) == 0;
        }
    }
}
