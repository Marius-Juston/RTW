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

    public NaiveContractionLB(Graph g) {
        this.g = g;
        if (0L == NaiveContractionLB.t0) {
            t0 = System.currentTimeMillis();
        }
        g.edgeArray();
    }


    private static boolean isFeasible(Graph h, int k, Set<XBitSet> minSeps) {
        SemiPID spid = new SemiPID(h, k, minSeps, false);
        return spid.isFeasible();
    }

    private static int widthOf(Graph h) {
        return SemiPID.decompose(h).width;
    }

    private static Set<XBitSet> minSeps(Graph h, int k) {
        MinSepsGenerator msg = new MinSepsGenerator(h, k);
        msg.generate();
        return msg.minSeps;
    }

    private static Set<Edge> filterEdges(Iterable<? extends Edge> edges, Minor minor) {
        Set<Edge> result = new HashSet<>();
        for (Edge e : edges) {
            if (minor.map[e.u] != minor.map[e.v]) {
                result.add(e);
            }
        }
        return result;
    }

    private static Edge bestCont(Iterable<? extends Edge> availables, Minor minor) {
        Graph h = minor.getGraph();
        Edge best = null;
        EdgeValue valueBest = null;
        for (Edge e : availables) {
            Edge f = convertEdge(e, minor);
            EdgeValue ev = new EdgeValue(f, h);
            ev.evaluate();
            if (null == valueBest ||
                    0 > ev.compareTo(valueBest)) {
                best = e;
                valueBest = ev;
            }
        }
        return best;
    }

    private static Edge convertEdge(Edge e, Minor minor) {
        return new Edge(minor.map[e.u], minor.map[e.v], minor.m);
    }

    public void lowerBound() {
        Set<Edge> availables = new HashSet<>(g.edgeList());
        Minor[] minor = new Minor[g.n + 1];
        minor[g.n] = new Minor(g);
        Graph h = g;
        int n = g.n;
        while (n > h.minDegree() << 1) {
            Edge e = bestCont(availables, minor[n]);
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
            if (BUDGET_LB < minSeps.size()) {
                break;
            }
            while (!isFeasible(h, lb, minSeps)) {
                lb++;
                minSeps = minSeps(h, lb);
                if (BUDGET_LB < minSeps.size()) {
                    break;
                }
            }
        }
        MinimalObstruction mo = new MinimalObstruction(h, lb - 1);
        obs = mo.minimal().composeWith(minor[n]);
    }

    static class EdgeValue implements Comparable<EdgeValue> {
        final Edge edge;
        final Graph h;
        int nMiss1;
        int deg1;
        int nMiss2;
        int deg2;

        EdgeValue(Edge edge, Graph h) {
            this.edge = edge;
            this.h = h;
        }

        static int compare(int nMiss1, int deg1, int nMiss2, int deg2) {
            if (nMiss1 * deg2 == nMiss2 * deg1) {
                return deg1 - deg2;
            } else {
                return nMiss1 * deg2 - nMiss2 * deg1;
            }
        }

        static int nMissings(int u, int v, Graph h) {
            int count = 0;
            XBitSet nb = h.neighborSet[u].removeBit(v);
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                count += nb.subtract(h.neighborSet[w]).cardinality() - 1;
            }

            return count / 2;
        }

        void evaluate() {
            int du = h.neighborSet[edge.u].cardinality();
            int dv = h.neighborSet[edge.v].cardinality();
            int mu = nMissings(edge.u, edge.v, h);
            int mv = nMissings(edge.v, edge.u, h);
            if (0 > EdgeValue.compare(mu, du, mv, dv)) {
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
        public int compareTo(EdgeValue ev) {
            int c = compare(nMiss1, deg1, ev.nMiss1, ev.deg1);
            if (0 != c) {
                return c;
            } else {
                return compare(nMiss2, deg2, ev.nMiss2, ev.deg2);
            }
        }

        @Override
        public boolean equals(Object o) {
            return o instanceof EdgeValue && 0 == this.compareTo((EdgeValue) o);
        }
    }
}
