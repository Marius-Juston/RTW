/*
 * removeEdge added, March 21, 2019
 * Copyright (c) 2016, 2019 Hisao Tamaki
 */
package io.github.twalgor.common;

import java.util.Arrays;
import java.util.HashSet;
import java.util.Set;

/**
 * This class provides a representation of tree-decompositions of graphs.
 * It is based on the {@code Graph} class for the representation of graphs.
 * Members representing the bags and tree edges are all public.
 * Reading from and writing to files, in the .td format of PACE challenge,
 * are provided.
 *
 * @author Hisao Tamaki
 */

public class TreeDecomposition {
    private static final boolean debug = false;
    /**
     * number of bags
     */
    public int nb;
    /**
     * intended width of this decomposition
     */
    public int width;
    /**
     * the graph decomposed
     */
    public Graph g;
    /**
     * array of bags, each of which is an int array listing vertices.
     * The length of this array is {@code nb + 1} as the bag number (index)[
     * starts from 1
     */
    public int[][] bags;
    /**
     * array of node degrees. {@code degree[i]} is the number of bags adjacent
     * to the ith bag.
     * The length of this array is {@code nb + 1} as the bag number (index)[
     * starts from 1.
     */
    public int[] degree;
    /**
     * array of int arrays representing neighbor lists.
     * {@code neighbor[i][j]} is the bag index (in {@bags} array) of
     * the jth bag adjacent to the ith bag.
     * The length of this array is {@code nb + 1} as the bag number (index)[
     * starts from 1.
     */
    public int[][] neighbor;
    /**
     * array of bags, each of which is an {@code XBitSet} representing
     * the set of vertices in the bag.
     * The length of this array is {@code nb + 1} as the bag number (index)[
     * starts from 1.
     */
    private XBitSet[] bagSets;
//  private static boolean debug = true;

    /**
     * Construct a tree decomposition with the specified number of bags,
     * intended width, and the graph decomposed.
     *
     * @param nb    the number of bags
     * @param width the intended width
     * @param g     the graph decomposed
     */
    public TreeDecomposition(final int nb, final int width, final Graph g) {
        this.nb = nb;
        this.width = width;
        this.g = g;
        bags = new int[nb + 1][];
        degree = new int[nb + 1];
        neighbor = new int[nb + 1][];
    }

    /**
     * Finds the index at which the given element
     * is found in the given array.
     *
     * @param x int value to be searched
     * @param a int array in which to find {@code x}
     * @return {@code i} such that {@code a[i] == x};
     * -1 if none such index exists
     */

    private static int indexOf(final int x, final int[] a) {
        return indexOf(x, a, a.length);
    }

    /**
     * Finds the index at which the given element
     * is found in the given array.
     *
     * @param x int value to be searched
     * @param a int array in which to find {@code x}
     * @param n the number of elements to be searched
     *          in the array
     * @return {@code i} such that {@code a[i] == x} and
     * 0 <= i <= n; -1 if none such index exists
     */
    private static int indexOf(final int x, final int[] a, final int n) {
        for (int i = 0; i < n; i++) {
            if (x == a[i]) {
                return i;
            }
        }
        return -1;
    }

    /**
     * Adds the given bag. The number of bags {@code nb} is incremented.
     *
     * @param bag int array representing the bag to be added
     */
    public int addBag(final int[] bag) {
        nb++;
        if (debug) {
            System.out.print(nb + "th bag:");
        }
        for (final int j : bag) {
            if (debug) {
                System.out.print(" " + j);
            }
        }
        if (debug) {
            System.out.println();
        }
        bags = Arrays.copyOf(bags, nb + 1);
        bags[nb] = bag;
        degree = Arrays.copyOf(degree, nb + 1);
        neighbor = Arrays.copyOf(neighbor, nb + 1);
        neighbor[nb] = new int[0];
        if (bagSets != null) {
            bagSets = Arrays.copyOf(bagSets, nb + 1);
            bagSets[nb] = new XBitSet(bag);
        }
        if (bag.length > width + 1) {
            width = bag.length - 1;
        }
        return nb;
    }

    /**
     * Adds an edge
     * the neighbor lists of both bags, as well as the degrees,
     * are updated
     *
     * @param i index of one bag of the edge
     * @param j index of the other bag of the edge
     */
    public void addEdge(final int i, final int j) {
        if (debug) {
            System.out.println("add deomposition edge (" + i + "," + j + ")");
        }
        addHalfEdge(i, j);
        addHalfEdge(j, i);
    }

    /**
     * Adds a bag to the neibhor list of another bag
     *
     * @param i index of the bag of which the neighbor list is updated
     * @param j index of the bag to be added to {@code neighbor[i]}
     */
    private void addHalfEdge(final int i, final int j) {
        if (neighbor[i] == null) {
            degree[i] = 1;
            neighbor[i] = new int[]{j};
        } else if (indexOf(j, neighbor[i]) < 0) {
            degree[i]++;
            neighbor[i] = Arrays.copyOf(neighbor[i], degree[i]);
            neighbor[i][degree[i] - 1] = j;
        }
    }

    /**
     * validates this target tree-decomposition
     * checking the three required conditions
     * The validation result is printed to the
     * standard output
     */
    public void validate() {
        System.out.println("validating nb = " + nb + ", ne = " + numberOfEdges());
        boolean error = false;
        if (!isConnected()) {
            System.out.println("is not connected ");
            error = true;
        }
        if (isCyclic()) {
            System.out.println("has a cycle ");
            error = true;
        }
        if (tooLargeBag()) {
            System.out.println("too Large bag ");
            error = true;
        }
        final int v = missinVertex();
        if (v >= 0) {
            System.out.println("a vertex " + v + " missing ");
            error = true;
        }
        final int[] edge = missingEdge();
        if (edge != null) {
            System.out.println("an edge " + Arrays.toString(edge) + " is missing ");
            error = true;
        }
        if (violatesConnectivity()) {
            System.out.println("connectivety property is violated ");
            error = true;
        }
        if (!error) {
            System.out.println("validation ok");
        } else {
            throw new RuntimeException("validatioin failed");
        }
    }

    /**
     * Checks if this tree-decomposition is connected as
     * a graph of bags
     *
     * @return {@code true} if this tree-decomposition is connected
     * {@cdoe false} otherwise
     */

    private boolean isConnected() {
        final boolean[] mark = new boolean[nb + 1];
        depthFirst(1, mark);
        for (int i = 1; i <= nb; i++) {
            if (!mark[i]) {
                return false;
            }
        }
        return true;
    }

    private void depthFirst(final int i, final boolean[] mark) {
        mark[i] = true;
        for (int a = 0; a < degree[i]; a++) {
            final int j = neighbor[i][a];
            if (!mark[j]) {
                depthFirst(j, mark);
            }
        }
    }

    /**
     * Checks if this tree-decomposition is acyclic as
     * a graph of bags
     *
     * @return {@code true} if this tree-decomposition is acyclic
     * {@cdoe false} otherwise
     */

    private boolean isCyclic() {
        final boolean[] mark = new boolean[nb + 1];
        return isCyclic(1, mark, 0);
    }

    private boolean isCyclic(final int i, final boolean[] mark,
                             final int parent) {
        mark[i] = true;
        for (int a = 0; a < degree[i]; a++) {
            final int j = neighbor[i][a];
            if (j == parent) {
                continue;
            }
            if (mark[j]) {
                return true;
            } else {
                final boolean b = isCyclic(j, mark, i);
                if (b) return true;
            }
        }
        return false;
    }

    /**
     * Checks if the bag size is within the declared
     * tree-width plus one
     *
     * @return {@code true} if there is some violating bag,
     * {@cdoe false} otherwise
     */
    private boolean tooLargeBag() {
        for (int i = 1; i <= nb; i++) {
            if (bags[i].length > width + 1) {
                return true;
            }
        }
        return false;
    }

    /**
     * Finds a vertex of the graph that does not appear
     * in any of the bags
     *
     * @return the missing vertex number; -1 if there is no
     * missing vertex
     */
    private int missinVertex() {
        for (int i = 0; i < g.n; i++) {
            if (!appears(i)) {
                return i;
            }
        }
        return -1;
    }

    /**
     * Checks if the given vertex appears in some bag
     * of this target tree-decomposition
     *
     * @param v vertex number
     * @return {@cod true} if vertex {@code v} appears in
     * some bag
     */
    private boolean appears(final int v) {
        for (int i = 1; i <= nb; i++) {
            if (indexOf(v, bags[i]) >= 0) {
                return true;
            }
        }
        return false;
    }

    /**
     * Checks if there is some edge not appearing in any
     * bag of this target tree-decomposition
     *
     * @return two element int array representing the
     * missing edge; null if there is no missing edge
     */
    private int[] missingEdge() {
        for (int i = 0; i < g.n; i++) {
            for (int h = g.neighborSet[i].nextSetBit(0); h >= 0;
                 h = g.neighborSet[i].nextSetBit(h + 1)) {
                if (!appears(i, h)) {
                    return new int[]{i, h};
                }
            }
        }
        return null;
    }

    /**
     * Checks if the edge between the two specified vertices
     * appear in some bag of this target tree-decomposition
     *
     * @param u one endvertex of the edge
     * @param v the other endvertex of the edge
     * @return {@code true} if this edge appears in some bag;
     * {@code false} otherwise
     */
    private boolean appears(final int u, final int v) {
        for (int i = 1; i <= nb; i++) {
            if (indexOf(u, bags[i]) >= 0 &&
                    indexOf(v, bags[i]) >= 0) {
                return true;
            }
        }
        return false;
    }

    /**
     * Checks if this target tree-decomposition violates
     * the connectivity condition for some vertex of the graph
     *
     * @return {@code true} if the condition is violated
     * for some vertex; {@code false} otherwise.
     */
    private boolean violatesConnectivity() {
//    for (int v = 1; v <= g.n; v++) {
        for (int v = 0; v < g.n; v++) {
            if (violatesConnectivity(v)) {
                System.out.println("v = " + v);
                return true;
            }
        }
        return false;
    }

    /**
     * Checks if this target tree-decomposition violates
     * the connectivity condition for the given vertex {@code v}
     *
     * @param v vertex number
     * @return {@code true} it the connectivity condition is violated
     * for vertex {@code v}
     */
    private boolean violatesConnectivity(final int v) {
        final boolean[] mark = new boolean[nb + 1];

        for (int i = 1; i <= nb; i++) {
            if (indexOf(v, bags[i]) >= 0) {
                markFrom(i, v, mark);
                break;
            }
        }

        for (int i = 1; i <= nb; i++) {
            if (!mark[i] && indexOf(v, bags[i]) >= 0) {
                return true;
            }
        }
        return false;
    }

    /**
     * Mark the tree nodes (bags) containing the given vertex
     * that are reachable from the bag numbered {@code i},
     * without going through the nodes already marked
     *
     * @param i    bag number
     * @param v    vertex number
     * @param mark boolean array recording the marks:
     *             {@code mark[v]} represents if vertex {@code v} is marked
     */
    private void markFrom(final int i, final int v, final boolean[] mark) {
        if (mark[i]) {
            return;
        }
        mark[i] = true;

        for (int j = 0; j < degree[i]; j++) {
            final int h = neighbor[i][j];
            if (indexOf(v, bags[h]) >= 0) {
                markFrom(h, v, mark);
            }
        }
    }

    /**
     * Computes the number of tree edges of this tree-decomosition,
     * which is the sum of the node degrees divides by 2
     *
     * @return the number of edges
     */
    private int numberOfEdges() {
        int count = 0;
        for (int i = 1; i <= nb; i++) {
            count += degree[i];
        }
        return count / 2;
    }

    /**
     * Returns the set of bags each represented as a bit set
     *
     * @return the set of bags
     */
    public Set<XBitSet> setOfBags() {
        final Set<XBitSet> bagSet = new HashSet<>();
        for (int b = 1; b <= nb; b++) {
            bagSet.add(new XBitSet(bags[b]));
        }
        return bagSet;
    }

    /**
     * Rerutn the tree of this tree-decompositoin as a graph
     * Vertex 0 of this graph representation is dummy
     *
     * @return the tree as a graph
     */
    public Graph toTree() {
        final Graph t = new Graph(nb + 1);
        t.neighborSet[0] = new XBitSet();
        for (int b = 1; b <= nb; b++) {
            t.neighborSet[b] = new XBitSet(neighbor[b]);
        }
        return t;
    }

    /**
     * Returns the bag at index b as a bit set
     *
     * @param b bag index
     * @return the bag at index b
     */
    public XBitSet bagAt(final int b) {
        return new XBitSet(bags[b]);
    }

    /**
     * Returns the union of the bags with index in the given index set
     *
     * @param ns index set
     * @return the union as a bit set
     */
    public XBitSet unionBags(final XBitSet ns) {
        final XBitSet union = new XBitSet();
        for (int b = ns.nextSetBit(0); b >= 0; b = ns.nextSetBit(b + 1)) {
            union.or(new XBitSet(bags[b]));
        }
        return union;
    }
}
