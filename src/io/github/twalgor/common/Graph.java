/*
 * Copyright (c) 2016, 2019, 2022, 2023 Hisao Tamaki
 */
package io.github.twalgor.common;

import io.github.twalgor.greedy.MMAF;

import java.io.*;
import java.util.*;

/**
 * This class provides a representation of undirected simple graphs.
 * The vertices are identified by non-negative integers
 * smaller than {@code n} where {@code n} is the number
 * of vertices of the graph.
 * The degree (the number of adjacent vertices) of each vertex
 * is stored in an array {@code degree} indexed by the vertex number
 * and the adjacency lists of each vertex
 * is also referenced from an array {@code neighbor} indexed by
 * the vertex number. These arrays as well as the int variable {@code n}
 * are public to allow easy access to the graph content.
 * Reading from and writing to files as well as some basic
 * graph algorithms, such as decomposition into connected components,
 * are provided.
 * <p>
 * {@code isInbound} method added 12 March, 2019
 * {@code getComponent} method added 22 October, 2019
 * major refactoring November 2019:
 * some methods are renamed to be more consistent with common terminology
 * several methods are moved from Util class
 * <p>
 * adjacency array neighbor removed: adjacency is represented only by neighborSet
 * 02 Jan 2020
 *
 * @author Hisao Tamaki
 */
public class Graph {
    /**
     * number of vertices
     */
    public final int n;

    /**
     * set representation of the adjacencies.
     * {@code neighborSet[v]} is the set of vertices
     * adjacent to vertex {@code v}
     */
    public final XBitSet[] neighborSet;

    /**
     * the set of all vertices, represented as an all-one
     * bit vector
     */
    public final XBitSet all;

    /**
     * Construct a graph with the specified number of
     * vertices and no edges.  Edges will be added by
     * the {@code addEdge} method
     *
     * @param n the number of vertices
     */
    public Graph(int n) {
        this.n = n;
        neighborSet = new XBitSet[n];
        for (int i = 0; i < n; i++) {
            neighborSet[i] = new XBitSet(n);
        }
        all = new XBitSet(n);
        for (int i = 0; i < n; i++) {
            all.set(i);
        }
    }

    /**
     * Read a graph from the specified file in {@code gr} format and
     * return the resulting {@code Graph} object.
     * The vertex numbers 1~n in the gr file format are
     * converted to 0~n-1 in the internal representation.
     *
     * @return the resulting {@code Graph} object; null if the reading fails
     */
    public static Graph readGraph(File file) {
        try {
            BufferedReader br = new BufferedReader(new FileReader(file));
            String line = br.readLine();
            while (!line.isEmpty() && 'c' == line.charAt(0)) {
                line = br.readLine();
            }
            if (!line.isEmpty() && 'p' == line.charAt(0)) {
                String[] s = line.split(" ");
                if (!"tw".equals(s[1])) {
                    throw new RuntimeException("!!Not treewidth instance");
                }
                int n = Integer.parseInt(s[2]);
                int m = Integer.parseInt(s[3]);
                Graph g = new Graph(n);

                for (int i = 0; i < m; i++) {
                    do {
                        line = br.readLine();
                    } while (line.startsWith("c"));
                    s = line.split(" ");
                    int u = Integer.parseInt(s[0]);
                    int v = Integer.parseInt(s[1]);
                    g.addEdge(u - 1, v - 1);
                }
                return g;
            } else {
                throw new RuntimeException("!!No problem descrioption");
            }

        } catch (FileNotFoundException e) {
            throw new RuntimeException(e);
        } catch (IOException e) {
            e.printStackTrace();
        }
        return null;
    }

    /**
     * Set the neighbor set of vertex {@code v}
     *
     * @param v  the vertex for which the neighbor set is to be set
     * @param nb the neighbor set
     */

    public void setNeighbors(int v, XBitSet nb) {
        neighborSet[v] = nb;
    }

    /**
     * Add an edge between two specified vertices.
     * This is done by adding each vertex to the neighborSet of the other
     * No effect if the specified edge is already present.
     *
     * @param u vertex (one end of the edge)
     * @param v vertex (the other end of the edge)
     */
    public void addEdge(int u, int v) {
        neighborSet[u].set(v);
        neighborSet[v].set(u);
    }

    /**
     * Remove an edge between two specified vertices.
     * No effect if the specified edge is already missing.
     *
     * @param u vertex (one end of the edge)
     * @param v vertex (the other end of the edge)
     */
    public void removeEdge(int u, int v) {
        neighborSet[u].clear(v);
        neighborSet[v].clear(u);
    }

    /**
     * Returns the number of edges of this graph
     *
     * @return the number of edges
     */
    public int numberOfEdges() {
        int count = 0;
        for (int i = 0; i < n; i++) {
            count += neighborSet[i].cardinality();
        }
        return count / 2;
    }

    /**
     * Inherit edges of the given graph into this graph,
     * according to the conversion tables for vertex numbers.
     *
     * @param g    graph
     * @param conv vertex conversion table from the given graph to
     *             this graph: if {@code v} is a vertex of graph {@code g}, then
     *             {@code conv[v]} is the corresponding vertex in this graph;
     *             {@code conv[v] = -1} if {@code v} does not have a corresponding vertex
     *             in this graph
     * @param inv  vertex conversion table from this graph to
     *             the argument graph: if {@code v} is a vertex of this graph,
     *             then {@code inv[v]} is the corresponding vertex in graph {@code g};
     *             it is assumed that {@code v} always have a corresponding vertex in
     *             graph g.
     *
     */
    public void inheritEdges(Graph g, int[] conv, int[] inv) {
        for (int v = 0; v < n; v++) {
            int x = inv[v];
            for (int y = g.neighborSet[x].nextSetBit(0); 0 <= y;
                 y = g.neighborSet[x].nextSetBit(y + 1)) {
                int u = conv[y];
                if (0 <= u) {
                    addEdge(u, v);
                }
            }
        }
    }

    /**
     * returns true if two vetices are adjacent to each other
     * in this targat graph
     *
     * @param u a vertex
     * @param v another vertex
     * @return {@code true} if {@code u} is adjcent to {@code v};
     * {@code false} otherwise
     */
    public boolean areAdjacent(int u, int v) {
        return neighborSet[u].get(v);
    }

    /**
     * returns the minimum degree, the smallest d such that
     * there is some vertex {@code v} with {@code degree[v]} = d,
     * of this target graph
     *
     * @return the minimum degree
     */
    public int minDegree() {
        if (0 == this.n) {
            return 0;
        }
        int min = neighborSet[0].cardinality();
        for (int v = 0; v < n; v++) {
            int d = neighborSet[v].cardinality();
            if (d < min) min = d;
        }
        return min;
    }

    /**
     * Computes the neighbor set for a given set of vertices
     *
     * @param set set of vertices
     * @return an {@code XBitSet} representing the neighbor set of
     * the given vertex set
     */
    public XBitSet neighborSet(XBitSet set) {
        XBitSet result = new XBitSet(n);
        for (int v = set.nextSetBit(0); 0 <= v;
             v = set.nextSetBit(v + 1)) {
            result.or(neighborSet[v]);
        }
        result.andNot(set);
        return result;
    }

    /**
     * list connected components in a given vertex set,
     * in two list: one for the full components of the given separator
     * and another for others
     *
     * @param vertices  set of vertices
     * @param separator separator
     * @param fulls     ArrayList in which to save full components
     * @param nonFulls  ArrayList in which to save non-full compnents
     */
    public void listComponents(XBitSet vertices, XBitSet separator,
                               Collection<? super XBitSet> fulls, Collection<? super XBitSet> nonFulls) {
        XBitSet rest = (XBitSet) vertices.clone();
        for (int v = rest.nextSetBit(0); 0 <= v;
             v = rest.nextSetBit(v + 1)) {
            XBitSet c = (XBitSet) neighborSet[v].clone();
            XBitSet toBeScanned = c.subtract(separator);
            c.set(v);
            while (!toBeScanned.isEmpty()) {
                XBitSet save = (XBitSet) c.clone();
                for (int w = toBeScanned.nextSetBit(0); 0 <= w;
                     w = toBeScanned.nextSetBit(w + 1)) {
                    c.or(neighborSet[w]);
                }
                toBeScanned = c.subtract(save);
                toBeScanned.andNot(separator);
            }
            if (separator.isSubset(c)) {
                fulls.add(c.subtract(separator));
            } else {
                nonFulls.add(c.subtract(separator));
            }
            rest.andNot(c);
        }
    }

    /**
     * Compute connected components of the subgraph of this target
     * induced by the given vertex set
     * by means of iterated bit operations
     * Introduced: Nov 18, 2019 by Hisao Tamaki
     *
     * @param vs the vertex set
     * @return the arrayList of connected components,
     * the vertex set of each component represented by a {@code XBitSet}
     */
    public ArrayList<XBitSet> componentsOf(XBitSet vs) {
        vs = (XBitSet) vs.clone();
        ArrayList<XBitSet> result = new ArrayList<>();

        for (int v = vs.nextSetBit(0); 0 <= v;
             v = vs.nextSetBit(v + 1)) {
            XBitSet c = (XBitSet) neighborSet[v].clone();
            XBitSet toBeScanned = c.intersectWith(vs);
            c.set(v);
            while (!toBeScanned.isEmpty()) {
                XBitSet save = (XBitSet) c.clone();
                for (int w = toBeScanned.nextSetBit(0); 0 <= w;
                     w = toBeScanned.nextSetBit(w + 1)) {
                    c.or(neighborSet[w]);
                }
                toBeScanned = c.subtract(save);
                toBeScanned.and(vs);
            }
            result.add(c.intersectWith(vs));
            vs.andNot(c);
        }

        return result;
    }

    /**
     * Compute connected components of this target graph after
     * the removal of the vertices in the given separator,
     * by means of iterated bit operations
     * Renamed from {@code getComponents}: Nov 18, 2019 by Hisao Tamaki
     *
     * @param separator set of vertices to be removed
     * @return the arrayList of connected components,
     * the vertex set of each component represented by a {@code XBitSet}
     */
    public ArrayList<XBitSet> separatedComponents(XBitSet separator) {
        ArrayList<XBitSet> result = new ArrayList<>();
        XBitSet rest = all.subtract(separator);
        for (int v = rest.nextSetBit(0); 0 <= v;
             v = rest.nextSetBit(v + 1)) {
            XBitSet c = (XBitSet) neighborSet[v].clone();
            XBitSet toBeScanned = c.subtract(separator);
            c.set(v);
            while (!toBeScanned.isEmpty()) {
                XBitSet save = (XBitSet) c.clone();
                for (int w = toBeScanned.nextSetBit(0); 0 <= w;
                     w = toBeScanned.nextSetBit(w + 1)) {
                    c.or(neighborSet[w]);
                }
                toBeScanned = c.subtract(save);
                toBeScanned.andNot(separator);
            }
            result.add(c.subtract(separator));
            rest.andNot(c);
        }
        return result;
    }

    /**
     * Compute the full components associated with the given separator,
     * by means of iterated bit operations
     *
     * @param separator set of vertices to be removed
     * @return the arrayList of full components,
     * the vertex set of each component represented by a {@code XBitSet}
     */
    public ArrayList<XBitSet> fullComponents(XBitSet separator) {
        ArrayList<XBitSet> result = new ArrayList<>();
        XBitSet rest = all.subtract(separator);
        for (int v = rest.nextSetBit(0); 0 <= v;
             v = rest.nextSetBit(v + 1)) {
            XBitSet c = (XBitSet) neighborSet[v].clone();
            XBitSet toBeScanned = c.subtract(separator);
            c.set(v);
            while (!toBeScanned.isEmpty()) {
                XBitSet save = (XBitSet) c.clone();
                for (int w = toBeScanned.nextSetBit(0); 0 <= w;
                     w = toBeScanned.nextSetBit(w + 1)) {
                    c.or(neighborSet[w]);
                }
                toBeScanned = c.subtract(save);
                toBeScanned.andNot(separator);
            }
            if (separator.isSubset(c)) {
                result.add(c.subtract(separator));
            }
            rest.andNot(c);
        }
        return result;
    }

    /**
     * Decides if the given vertex set is a potential maixmal clique of
     * this target graph
     *
     * @param vs the vertex set
     * @return {@cod true} if the vertex set is a potential maximal clique
     * {@code false} otherwise
     *
     */
    public boolean isPMC(XBitSet vs) {
        int[] va = vs.toArray();
        XBitSet[] toCover = new XBitSet[va.length];
        for (int i = 0; i < va.length; i++) {
            toCover[i] = vs.subtract(neighborSet[va[i]]);
            toCover[i].clear(va[i]);
        }
        Iterable<XBitSet> components = separatedComponents(vs);
        for (XBitSet compo : components) {
            XBitSet sep = neighborSet(compo);
            if (sep.equals(vs)) {
                return false;
            }
            for (int i = 0; i < va.length; i++) {
                if (sep.get(va[i])) {
                    toCover[i].andNot(sep);
                }
            }
        }
        for (int i = 0; i < va.length; i++) {
            if (!toCover[i].isEmpty()) {
                return false;
            }
        }
        return true;
    }

    /**
     * Checks if the given induced subgraph of this target graph is connected.
     *
     * @param vertices the set of vertices inducing the subraph
     * @return {@code true} if the subgrpah is connected; {@code false} otherwise
     */

    public boolean isConnected(XBitSet vertices) {
        int v = vertices.nextSetBit(0);
        if (0 > v) {
            return true;
        }

        XBitSet c = (XBitSet) neighborSet[v].clone();
        XBitSet toScan = c.intersectWith(vertices);
        c.set(v);
        while (!toScan.isEmpty()) {
            XBitSet save = (XBitSet) c.clone();
            for (int w = toScan.nextSetBit(0); 0 <= w;
                 w = toScan.nextSetBit(w + 1)) {
                c.or(neighborSet[w]);
            }
            toScan = c.subtract(save);
            toScan.and(vertices);
        }
        return vertices.isSubset(c);
    }


    /**
     * Decides if the given vertex set is a clique of this target graph.
     *
     * @param vs the vertex set
     * @return {@code true} if {@code vs} is a clique
     * {@code false} otherwise.
     */

    public boolean isClique(XBitSet vs) {
        for (int v = vs.nextSetBit(0); 0 <= v; v = vs.nextSetBit(v + 1)) {
            XBitSet nb = (XBitSet) neighborSet[v].clone();
            nb.set(v);
            if (!vs.isSubset(nb)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Decides if the given vertex set is an almost-clique of this target graph.
     *
     * @param vs the vertex set
     * @return {@code true} if {@code vs} is an almost-clique
     * {@code false} otherwise.
     */

    public boolean isAlmostClique(XBitSet vs) {
        for (int v = vs.nextSetBit(0); 0 <= v; v = vs.nextSetBit(v + 1)) {
            if (isClique(vs.removeBit(v))) {
                return true;
            }
        }
        return false;
    }

    /**
     * Decides if the given pair of vertex sets forms a biclique of this target graph.
     *
     * @param x the first vertex set
     * @param y the second vertex set
     * @return {@code true} if the pair {@code (x, y)} is a biclique
     * {@code false} otherwise.
     */

    public boolean isBiclique(XBitSet x, XBitSet y) {
        for (int v = x.nextSetBit(0); 0 <= v; v = x.nextSetBit(v + 1)) {
            if (!y.isSubset(neighborSet[v])) {
                return false;
            }
        }
        return true;
    }

    /**
     * Decides if the given vertex set is a cliquish in this target graph,
     * in the sense that filling the neighborhood of each component separated
     * by this vertex set makes the vertex set into a clique.
     *
     * @param vs the vertex set
     * @return {@code true} if {@code vs} is cliquish
     * {@code false} otherwise.
     */

    public boolean isCliquish(XBitSet vs) {
        return isCliquish(vs, separatedComponents(vs));
    }

    /**
     * Decides if the given vertex set is a cliquish in this target graph,
     * in the sense that filling the neighborhood of each component separated
     * by this vertex set makes the vertex set into a clique.
     *
     * @param vs         the vertex set
     * @param components AraryList of components the target graph separated by vs
     * @return {@code true} if {@code vs} is cliquish
     * {@code false} otherwise.
     */

    private boolean isCliquish(XBitSet vs, ArrayList<? extends XBitSet> components) {
        XBitSet[] neighborhoods = new XBitSet[components.size()];
        for (int i = 0; i < components.size(); i++) {
            neighborhoods[i] = neighborSet(components.get(i));
        }

        for (int v = vs.nextSetBit(0); 0 <= v; v = vs.nextSetBit(v + 1)) {
            XBitSet na = vs.subtract(neighborSet[v]);
            na.clear(v);
            for (int w = na.nextSetBit(0); 0 <= w; w = na.nextSetBit(w + 1)) {
                boolean covered = false;
                for (XBitSet nb : neighborhoods) {
                    if (nb.get(v) && nb.get(w)) {
                        covered = true;
                        break;
                    }
                }
                if (!covered) {
                    return false;
                }
            }
        }
        return true;
    }

    public boolean isWellSeparating(XBitSet bag) {
        return isWellFormedBag(bag);
    }

    private boolean isWellFormedBag(XBitSet bag) {
        Iterable<XBitSet> components = separatedComponents(bag);
        for (XBitSet compo : components) {
            XBitSet sep = neighborSet(compo);
            if (sep.equals(bag)) {
                return false;
            }
            List<XBitSet> fulls = fullComponents(sep);
            if (1 >= fulls.size()) {
                return false;
            }
            XBitSet inner = null;
            for (XBitSet full : fulls) {
                if (full.intersects(bag)) {
                    inner = full;
                }
            }
            if (null == inner) {
                return false;
            }
        }
        return true;
    }

    /**
     * fill the specified vertex set into a clique
     * bug fixed March 17, 2019: was adding self loops
     *
     * @param vertexSet vertex set to be filled
     */
    public void fill(XBitSet vertexSet) {
        for (int v = vertexSet.nextSetBit(0); 0 <= v;
             v = vertexSet.nextSetBit(v + 1)) {
            XBitSet missing = vertexSet.subtract(neighborSet[v]);
            missing.clear(v);
            for (int w = missing.nextSetBit(v + 1); 0 <= w;
                 w = missing.nextSetBit(w + 1)) {
                addEdge(v, w);
            }
        }
    }


    /**
     * Create a copy of this target graph
     *
     * @return the copy of this graph
     */
    public Graph copy() {
        Graph tmp = new Graph(n);
        for (int v = 0; v < n; v++) {
            tmp.neighborSet[v] = (XBitSet) neighborSet[v].clone();
        }
        return tmp;
    }


    @Override
    public int hashCode() {
        int c = 0;
        for (int v = 0; v < n; v++) {
            c += neighborSet[v].hashCode();
        }
        return c;
    }

    @Override
    public boolean equals(Object x) {
        Graph g = (Graph) x;
        if (n != g.n) {
            return false;
        }
        for (int v = 0; v < n; v++) {
            if (!neighborSet[v].equals(g.neighborSet[v])) {
                return false;
            }
        }
        return true;
    }


    /**
     * Returns the list of edges as an ArrayList
     *
     * @return ArrayList of edges
     */
    public ArrayList<Edge> edgeList() {
        ArrayList<Edge> list = new ArrayList<>();
        for (int v = 0; v < n; v++) {
            XBitSet nb = neighborSet[v];
            for (int w = nb.nextSetBit(0); 0 <= w; w = nb.nextSetBit(w + 1)) {
                if (v < w) {
                    list.add(new Edge(v, w, n));
                }
            }
        }
        return list;
    }


    /**
     * Returns the list of edges as an array
     *
     * @return Edge array
     */
    public Edge[] edgeArray() {
        ArrayList<Edge> list = edgeList();
        Edge[] edges = new Edge[list.size()];
        return list.toArray(edges);
    }

    /**
     * Returns a set of potential maximal cliques local to the given vertex set
     * as given by a greedy minimal triangulatio of the graph local to the vertex set
     *
     * @param vs vertex set
     * @return the set of potenial maximal cliques
     */
    public Set<XBitSet> localPMCs(XBitSet vs) {
        Set<XBitSet> pmcs = new HashSet<>();
        LocalGraph lg = new LocalGraph(this, vs);
        MMAF mmaf = new MMAF(lg.h);
        mmaf.triangulate();
        Chordal chordal = new Chordal(lg.h);
        for (XBitSet clique : chordal.maximalCliques()) {
            XBitSet pmc = clique.convert(lg.inv);
            pmcs.add(pmc);
        }
        return pmcs;
    }
}
