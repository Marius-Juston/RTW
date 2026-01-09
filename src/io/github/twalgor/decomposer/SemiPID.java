package io.github.twalgor.decomposer;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.Subgraph;
import io.github.twalgor.common.TreeDecomposition;
import io.github.twalgor.common.XBitSet;
import io.github.twalgor.minseps.MinSepsGenerator;
import io.github.twalgor.sieve.SubblockSieve;

import java.util.*;

public class SemiPID {
    private static final int LINE_LENGTH = 50;
    private static final boolean CONSTRUCT_TD = false;
    private final int k;
    private final Graph g;
    private final boolean pmcOnly;
    private Set<? extends XBitSet> minSeps;
    private Map<XBitSet, XBitSet> feasiblesMap;

    private SubblockSieve[] sieve;
    private SubblockSieve[] sieveForRoot;

    private XBitSet root;
    private int[] convForRoot;
    private int[] invForRoot;

    public SemiPID(final Graph g, final int k, final boolean pmcOnly) {
        this.g = g;
        this.k = k;
        this.pmcOnly = pmcOnly;
        final MinSepsGenerator msg = new MinSepsGenerator(g, k);
        msg.generate();
        minSeps = msg.minSeps;
    }

    public SemiPID(final Graph g, final int k, final Set<? extends XBitSet> minSeps, final boolean pmcOnly) {
        this.g = g;
        this.k = k;
        this.minSeps = minSeps;
        this.pmcOnly = pmcOnly;
    }

    public static TreeDecomposition decompose(final Graph g) {
        return decompose(g, false);
    }

    private static TreeDecomposition decompose(final Graph g, final boolean pmcOnly) {
        for (int k = g.minDegree(); k < g.n; k++) {
            final SemiPID spid = new SemiPID(g, k, pmcOnly);
            final TreeDecomposition td = spid.decompose();
            if (td != null) {
                return td;
            }
        }
        assert false : g.n + ", " + g.numberOfEdges();
        return null;
    }

    private static String spaces(final int n) {
        return " ".repeat(Math.max(0, n));
    }


    private TreeDecomposition decompose() {
        if (k >= g.n - 1) {
            final TreeDecomposition td = new TreeDecomposition(0, g.n - 1, g);
            td.addBag(g.all.toArray());
            td.degree[1] = 0;
            td.neighbor[1] = new int[0];
            return td;
        }
        if (!g.isConnected(g.all)) {
            final ArrayList<XBitSet> components = g.componentsOf(g.all);
            final TreeDecomposition td = new TreeDecomposition(0, 0, g);
            for (final XBitSet compo : components) {
                final Subgraph sub = new Subgraph(g, compo);
                final SemiPID spid = new SemiPID(sub.h, k, null, pmcOnly);
                final TreeDecomposition td1 = spid.decompose();
                if (td1 == null) {
                    return null;
                }
                final int base = td.nb;
                for (int b1 = 1; b1 <= td1.nb; b1++) {
                    final int b = td.addBag(
                            new XBitSet(td1.bags[b1]).convert(sub.inv).toArray());
                    td.degree[b] = td1.degree[b1];
                    assert td1.neighbor[b1] != null;
                    assert td.neighbor != null;
                    td.neighbor[b] = new int[td1.neighbor[b1].length];
                    for (int i = 0; i < td1.neighbor[b1].length; i++) {
                        td.neighbor[b][i] = td1.neighbor[b1][i] + base;
                    }
                }
                if (base != 0) {
                    td.addEdge(1, base + 1);
                }
                if (td1.width > td.width) {
                    td.width = td1.width;
                }
            }
            return td;
        }
        if (minSeps == null) {
            final MinSepsGenerator msg = new MinSepsGenerator(g, k);
            msg.generate();
            minSeps = msg.minSeps;
        }

        dp();

        root = findRoot();
        if (root == null) {
            return null;
        }
        final TreeDecomposition td = new TreeDecomposition(0, k, g);
        fillTD(root, g.all, td);
        return td;
    }

    public boolean isFeasible() {
        if (k >= g.n - 1) {
            return true;
        }
        if (!g.isConnected(g.all)) {
            final Iterable<XBitSet> components = g.componentsOf(g.all);
            for (final XBitSet compo : components) {
                final Subgraph sub = new Subgraph(g, compo);
                final SemiPID spid = new SemiPID(sub.h, k, null, pmcOnly);
                if (!spid.isFeasible()) {
                    return false;
                }
            }
            return true;
        }

        if (minSeps == null) {
            final MinSepsGenerator msg = new MinSepsGenerator(g, k);
            msg.generate();
            minSeps = msg.minSeps;
        }

        dp();
        root = findRoot();
        return root != null;
    }

    public TreeDecomposition getTD() {
        final TreeDecomposition td = new TreeDecomposition(0, k, g);
        fillTD(root, g.all, td);
        return td;
    }

    private void dp() {
        List<XBitSet> minSeparateds = new ArrayList<>();

        for (final XBitSet sep : minSeps) {
            assert sep.cardinality() <= k;
            final Iterable<XBitSet> fulls = g.fullComponents(sep);
            for (final XBitSet full : fulls) {
                if (isSmall(full)) {
                    minSeparateds.add(full);
                }
            }
        }

        minSeparateds.sort(XBitSet.cardinalityComparator);

        feasiblesMap = new HashMap<>();

        sieve = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            sieve[v] = new SubblockSieve(g, k + 1);
        }

        for (final XBitSet component : minSeparateds) {
            final XBitSet sep = g.neighborSet(component);
            final XBitSet cap = findCap(component, sep, null);
            if (cap != null) {
                feasiblesMap.put(component, cap);
                sieve[component.nextSetBit(0)].add(component, sep);
            }
        }
    }


    private XBitSet findRoot() {
        for (final XBitSet cand : feasiblesMap.keySet()) {
            final XBitSet candSep = g.neighborSet(cand);
            if (isAllFeasible(candSep)) {
                return candSep;
            }
        }

        final int[] count = new int[g.n];

        for (final XBitSet f : feasiblesMap.keySet()) {
            for (int v = f.nextSetBit(0); v >= 0; v = f.nextSetBit(v + 1)) {
                count[v]++;
            }
        }

        final Integer[] ord = new Integer[g.n];
        for (int v = 0; v < g.n; v++) {
            ord[v] = v;
        }
        Arrays.sort(ord, (u, v) -> count[u] == count[v] ? u - v : count[u] - count[v]);


        convForRoot = new int[g.n];
        invForRoot = new int[g.n];
        for (int i = 0; i < g.n; i++) {
            invForRoot[i] = ord[i];
            convForRoot[ord[i]] = i;
        }

        sieveForRoot = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            sieveForRoot[v] = new SubblockSieve(g, k + 1);
        }
        for (final XBitSet feasible : feasiblesMap.keySet()) {
            final int v0 = smallestForRoot(feasible);
            final XBitSet sep = g.neighborSet(feasible);
            sieveForRoot[v0].add(feasible, sep);
        }

        final XBitSet forced = new XBitSet(g.n);
        for (int i = 0; i < k + 1; i++) {
            final int v0 = ord[i];
            final Iterable<XBitSet> candidates = sieveForRoot[v0].get(g.all, new XBitSet());
            for (final XBitSet cand : candidates) {

                final XBitSet candSep = g.neighborSet(cand);
                if (forced.isSubset(candSep)) {
                    final Collection<XBitSet> fulls = new ArrayList<>();
                    final Collection<XBitSet> nonFulls = new ArrayList<>();
                    g.listComponents(g.all.subtract(cand.unionWith(candSep)), candSep, fulls, nonFulls);
                    assert !fulls.isEmpty();
                    XBitSet largest = null;
                    for (final XBitSet full : fulls) {
                        if (largest == null || full.cardinality() > largest.cardinality()) {
                            largest = full;
                        }
                    }


                    boolean smallInfeasible = false;
                    for (final XBitSet full : fulls) {
                        if (full != largest &&
                                feasiblesMap.get(full) == null) {
                            smallInfeasible = true;
                        }
                    }
                    for (final XBitSet compo : nonFulls) {
                        if (feasiblesMap.get(compo) == null) {
                            smallInfeasible = true;
                        }
                    }

                    if (smallInfeasible) {
                        continue;
                    }
                    final XBitSet cap = findCapForRoot(largest, candSep, null);

                    if (cap != null) {
                        return cap;
                    }
                } else {
                    final XBitSet union = forced.unionWith(candSep);
                    if (union.cardinality() > k + 1) {
                        continue;
                    }
                    final XBitSet rest = g.all.subtract(union).subtract(cand);

                    final XBitSet cap = tryUnionForRoot(rest, union, null);

                    if (cap != null) {
                        return cap;
                    }
                }
            }
            forced.set(v0);
            if (i == k) {
                if (g.fullComponents(forced).isEmpty() &&
                        g.isCliquish(forced) &&
                        isAllFeasible(forced)) {
                    return forced;
                }
            }
        }
        return null;
    }

    private int smallestForRoot(final XBitSet compo) {
        return invForRoot[compo.convert(convForRoot).nextSetBit(0)];
    }

    private boolean isAllFeasible(final XBitSet cap) {
        final Iterable<XBitSet> components = g.componentsOf(g.all.subtract(cap));
        for (final XBitSet compo : components) {
            if (feasiblesMap.get(compo) == null) {
                return false;
            }
        }
        return true;
    }


    private boolean isSmall(final XBitSet component) {
        return 2 * component.cardinality() <=
                g.n - (g.neighborSet(component).cardinality());
    }

    private XBitSet findCap(final XBitSet component, final XBitSet sep, final XBitSet knownCap) {
        if (knownCap != null && sep.isSubset(knownCap)) {
            System.out.println(indent(component) + "findCap " + component + ", " + sep);
            System.out.println(indent(component) + "knownCap is " + knownCap);
        }
        if (component.cardinality() + sep.cardinality() <= k + 1 &&
                g.isClique(component)) {
            return component.unionWith(sep);
        }
        final int v0 = component.nextSetBit(0);

        final Iterable<XBitSet> candidates = sieve[v0].get(component, sep);
        for (final XBitSet cand : candidates) {
            final XBitSet candSep = g.neighborSet(cand);
            if (knownCap != null && sep.isSubset(knownCap)) {
                System.out.println(indent(component) + "cand = " + cand + ", candSep = " + candSep);
            }
            if (sep.isSubset(candSep)) {
                if (otherFullsAllFeasible(candSep, cand, component)) {
                    return candSep;
                } else {
                    continue;
                }
            }
            final XBitSet union = sep.unionWith(candSep);
            assert !union.equals(sep);
            assert union.cardinality() <= k + 1;
            final XBitSet cap = tryUnion(component.subtract(cand).subtract(union), union, knownCap);
            if (knownCap != null && sep.isSubset(knownCap)) {
                System.out.println(indent(component) + "cap = " + cap);
            }
            if (cap != null) {
                return cap;
            }
        }
        if (knownCap != null && sep.isSubset(knownCap)) {
            System.out.println(indent(component) + "try adding " + v0 + " to the bag");
        }
        return tryUnion(component.removeBit(v0), sep.addBit(v0), knownCap);
    }

    private boolean otherFullsAllFeasible(final XBitSet candSep, final XBitSet cand, final XBitSet component) {
        final Collection<XBitSet> fulls = new ArrayList<>();
        final Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(component.subtract(cand).subtract(candSep), candSep, fulls, nonFulls);
        for (final XBitSet full : fulls) {
//      System.out.println("full " + full + " examined");
            if (feasiblesMap.get(full) == null) {
                return false;
            }
        }
        return true;
    }

    private XBitSet tryUnion(final XBitSet scope, final XBitSet union, final XBitSet knownCap) {
        if (knownCap != null && union.isSubset(knownCap)) {
            System.out.println(indent(scope) + "tryUnion0 " +
                    scope + ", " + union);
        }
        final ArrayList<XBitSet> fulls = new ArrayList<>();
        final Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(scope, union, fulls, nonFulls);
        for (final XBitSet compo : nonFulls) {
            if (feasiblesMap.get(compo) == null) {
                if (knownCap != null && union.isSubset(knownCap)) {
                    System.out.println(indent(scope) + "infeasible, returninig null, compo = " + compo);
                }
                return null;
            }
        }
        if (fulls.isEmpty()) {
            if (!pmcOnly || g.isCliquish(union)) {
                return union;
            } else {
                return null;
            }
        }
        if (fulls.size() >= 2) {
            for (final XBitSet full : fulls) {
                if (feasiblesMap.get(full) == null) {
                    return null;
                }
            }
            return union;
        }
        if (union.cardinality() == k + 1) {
            return null;
        }
        final XBitSet full = fulls.get(0);
        return findCap(full, union, knownCap);
    }

    private XBitSet findCapForRoot(final XBitSet component, final XBitSet sep, final XBitSet capKnown) {
        if (capKnown != null && sep.isSubset(capKnown) &&
                capKnown.isSubset(component.unionWith(sep))) {
            System.out.println(indent(component) +
                    "compo:" + component + " and sep:" + sep +
                    " consistent with known cap " + capKnown);
        }
        if (component.cardinality() + sep.cardinality() <= k + 1 &&
                g.isClique(component)) {
            return component.unionWith(sep);
        }
        final int v0 = smallestForRoot(component);

        final ArrayList<XBitSet> candidates = sieveForRoot[v0].get(component, sep);

        for (final XBitSet cand : candidates) {
            final XBitSet candSep = g.neighborSet(cand);
            final XBitSet union = sep.unionWith(candSep);
            assert !union.equals(sep);
            assert union.cardinality() <= k + 1;
            final XBitSet cap = tryUnionForRoot(component.subtract(cand).subtract(union), union, capKnown);
            if (cap != null) {
                return cap;
            }
        }
        return tryUnionForRoot(component.removeBit(v0), sep.addBit(v0), capKnown);
    }

    private XBitSet tryUnionForRoot(final XBitSet scope, final XBitSet union, final XBitSet capKnown) {
        if (capKnown != null && union.isSubset(capKnown) &&
                capKnown.isSubset(scope.unionWith(union))) {
            System.out.println(indent(scope) + "tryUnionForRoot" +
                    ", scope:" + scope + " and union:" + union +
                    " consistent with known cap " + capKnown);
        }

        final ArrayList<XBitSet> fulls = new ArrayList<>();
        final ArrayList<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(scope, union, fulls, nonFulls);
        for (final XBitSet compo : nonFulls) {
            if (feasiblesMap.get(compo) == null) {
                return null;
            }
        }
        if (fulls.isEmpty()) {
            if (!pmcOnly || g.isCliquish(union)) {
                return union;
            } else {
                return null;
            }
        }
        XBitSet fullToExtend = null;
        if (fulls.size() == 1) {
            fullToExtend = fulls.get(0);
        } else {
            for (final XBitSet full : fulls) {
                if (feasiblesMap.get(full) != null) {
                    continue;
                }
                if (isSmall(full)) {
                    return null;
                } else {
                    assert fullToExtend == null;
                    fullToExtend = full;
                }
            }
            if (fullToExtend == null) {
                return union;
            }
        }
        if (union.cardinality() == k + 1) {
            return null;
        }
        return findCapForRoot(fullToExtend, union, capKnown);
    }

    private int fillTD(final XBitSet bag, final XBitSet component, final TreeDecomposition td) {
        if (CONSTRUCT_TD) {
            System.out.println("fillTD: bag = " + bag);
            System.out.println(" component = " + component);
        }
        final int r = td.addBag(bag.toArray());
        if (bag.cardinality() > td.width + 1) {
            td.width = bag.cardinality() - 1;
        }
        final Iterable<XBitSet> components = g.componentsOf(component.subtract(bag));
        for (final XBitSet compo : components) {
            final XBitSet cap = feasiblesMap.get(compo);
            assert cap != null : "compo = " + compo +
                    "\nsep = " + g.neighborSet(compo) +
                    "\nbag = " + bag;
            final int b = fillTD(cap, compo, td);
            td.addEdge(r, b);
        }
        return r;
    }

    private String indent(final XBitSet compo) {
        return spaces((g.n - compo.cardinality()) * LINE_LENGTH / g.n);
    }
}

