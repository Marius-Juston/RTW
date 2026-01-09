package io.github.twalgor.common;

public class Edge implements Comparable<Edge> {
    public final int u;
    public final int v;
    private final int n;

    public Edge(final int u, final int v, final int n) {
        if (u < v) {
            this.u = u;
            this.v = v;
        } else {
            this.u = v;
            this.v = u;
        }
        this.n = n;
    }

    @Override
    public int hashCode() {
        return u * n + v;
    }

    @Override
    public String toString() {
        return "(" + u + ", " + v + ")";
    }

    @Override
    public boolean equals(final Object x) {
        final Edge e = (Edge) x;
        return u == e.u && v == e.v;
    }

    @Override
    public int compareTo(final Edge e) {
        if (u != e.u) {
            return u - e.u;
        }
        return v - e.v;
    }
}