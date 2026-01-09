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

    public SemiPID(Graph g, int k, boolean pmcOnly) {
        this.g = g;
        this.k = k;
        this.pmcOnly = pmcOnly;
        MinSepsGenerator msg = new MinSepsGenerator(g, k);
        msg.generate();
        minSeps = msg.minSeps;
    }

    public SemiPID(Graph g, int k, Set<? extends XBitSet> minSeps, boolean pmcOnly) {
        this.g = g;
        this.k = k;
        this.minSeps = minSeps;
        this.pmcOnly = pmcOnly;
    }

    public static TreeDecomposition decompose(Graph g) {
        return decompose(g, false);
    }

    private static TreeDecomposition decompose(Graph g, boolean pmcOnly) {
        for (int k = g.minDegree(); k < g.n; k++) {
            SemiPID spid = new SemiPID(g, k, pmcOnly);
            TreeDecomposition td = spid.decompose();
            if (null != td) {
                return td;
            }
        }
        return null;
    }

    private static String spaces(int n) {
        return " ".repeat(Math.max(0, n));
    }


    private TreeDecomposition decompose() {
        if (k >= g.n - 1) {
            TreeDecomposition td = new TreeDecomposition(0, g.n - 1, g);
            td.addBag(g.all.toArray());
            td.degree[1] = 0;
            td.neighbor[1] = new int[0];
            return td;
        }
        if (!g.isConnected(g.all)) {
            ArrayList<XBitSet> components = g.componentsOf(g.all);
            TreeDecomposition td = new TreeDecomposition(0, 0, g);
            for (XBitSet compo : components) {
                Subgraph sub = new Subgraph(g, compo);
                SemiPID spid = new SemiPID(sub.h, k, null, pmcOnly);
                TreeDecomposition td1 = spid.decompose();
                if (null == td1) {
                    return null;
                }
                int base = td.nb;
                for (int b1 = 1; b1 <= td1.nb; b1++) {
                    int b = td.addBag(
                            new XBitSet(td1.bags[b1]).convert(sub.inv).toArray());
                    td.degree[b] = td1.degree[b1];
                    td.neighbor[b] = new int[td1.neighbor[b1].length];
                    for (int i = 0; i < td1.neighbor[b1].length; i++) {
                        td.neighbor[b][i] = td1.neighbor[b1][i] + base;
                    }
                }
                if (0 != base) {
                    td.addEdge(1, base + 1);
                }
                if (td1.width > td.width) {
                    td.width = td1.width;
                }
            }
            return td;
        }
        if (null == this.minSeps) {
            MinSepsGenerator msg = new MinSepsGenerator(g, k);
            msg.generate();
            minSeps = msg.minSeps;
        }

        dp();

        root = findRoot();
        if (null == this.root) {
            return null;
        }
        TreeDecomposition td = new TreeDecomposition(0, k, g);
        fillTD(root, g.all, td);
        return td;
    }

    public boolean isFeasible() {
        if (k >= g.n - 1) {
            return true;
        }
        if (!g.isConnected(g.all)) {
            Iterable<XBitSet> components = g.componentsOf(g.all);
            for (XBitSet compo : components) {
                Subgraph sub = new Subgraph(g, compo);
                SemiPID spid = new SemiPID(sub.h, k, null, pmcOnly);
                if (!spid.isFeasible()) {
                    return false;
                }
            }
            return true;
        }

        if (null == this.minSeps) {
            MinSepsGenerator msg = new MinSepsGenerator(g, k);
            msg.generate();
            minSeps = msg.minSeps;
        }

        dp();
        root = findRoot();
        return null != this.root;
    }

    public TreeDecomposition getTD() {
        TreeDecomposition td = new TreeDecomposition(0, k, g);
        fillTD(root, g.all, td);
        return td;
    }

    private void dp() {
        List<XBitSet> minSeparateds = new ArrayList<>();

        for (XBitSet sep : minSeps) {

            Iterable<XBitSet> fulls = g.fullComponents(sep);
            for (XBitSet full : fulls) {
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

        for (XBitSet component : minSeparateds) {
            XBitSet sep = g.neighborSet(component);
            XBitSet cap = findCap(component, sep, null);
            if (null != cap) {
                feasiblesMap.put(component, cap);
                sieve[component.nextSetBit(0)].add(component, sep);
            }
        }
    }


    private XBitSet findRoot() {
        for (XBitSet cand : feasiblesMap.keySet()) {
            XBitSet candSep = g.neighborSet(cand);
            if (isAllFeasible(candSep)) {
                return candSep;
            }
        }

        int[] count = new int[g.n];

        for (XBitSet f : feasiblesMap.keySet()) {
            for (int v = f.nextSetBit(0); 0 <= v; v = f.nextSetBit(v + 1)) {
                count[v]++;
            }
        }

        Integer[] ord = new Integer[g.n];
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
        for (XBitSet feasible : feasiblesMap.keySet()) {
            int v0 = smallestForRoot(feasible);
            XBitSet sep = g.neighborSet(feasible);
            sieveForRoot[v0].add(feasible, sep);
        }

        XBitSet forced = new XBitSet(g.n);
        for (int i = 0; i < k + 1; i++) {
            int v0 = ord[i];
            Iterable<XBitSet> candidates = sieveForRoot[v0].get(g.all, new XBitSet());
            for (XBitSet cand : candidates) {

                XBitSet candSep = g.neighborSet(cand);
                if (forced.isSubset(candSep)) {
                    Collection<XBitSet> fulls = new ArrayList<>();
                    Collection<XBitSet> nonFulls = new ArrayList<>();
                    g.listComponents(g.all.subtract(cand.unionWith(candSep)), candSep, fulls, nonFulls);

                    XBitSet largest = null;
                    for (XBitSet full : fulls) {
                        if (null == largest || full.cardinality() > largest.cardinality()) {
                            largest = full;
                        }
                    }


                    boolean smallInfeasible = false;
                    for (XBitSet full : fulls) {
                        if (full != largest &&
                                null == this.feasiblesMap.get(full)) {
                            smallInfeasible = true;
                        }
                    }
                    for (XBitSet compo : nonFulls) {
                        if (null == this.feasiblesMap.get(compo)) {
                            smallInfeasible = true;
                        }
                    }

                    if (smallInfeasible) {
                        continue;
                    }
                    XBitSet cap = findCapForRoot(largest, candSep, null);

                    if (null != cap) {
                        return cap;
                    }
                } else {
                    XBitSet union = forced.unionWith(candSep);
                    if (union.cardinality() > k + 1) {
                        continue;
                    }
                    XBitSet rest = g.all.subtract(union).subtract(cand);

                    XBitSet cap = tryUnionForRoot(rest, union, null);

                    if (null != cap) {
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

    private int smallestForRoot(XBitSet compo) {
        return invForRoot[compo.convert(convForRoot).nextSetBit(0)];
    }

    private boolean isAllFeasible(XBitSet cap) {
        Iterable<XBitSet> components = g.componentsOf(g.all.subtract(cap));
        for (XBitSet compo : components) {
            if (null == this.feasiblesMap.get(compo)) {
                return false;
            }
        }
        return true;
    }


    private boolean isSmall(XBitSet component) {
        return 2 * component.cardinality() <=
                g.n - (g.neighborSet(component).cardinality());
    }

    private XBitSet findCap(XBitSet component, XBitSet sep, XBitSet knownCap) {
        if (null != knownCap && sep.isSubset(knownCap)) {
            System.out.println(indent(component) + "findCap " + component + ", " + sep);
            System.out.println(indent(component) + "knownCap is " + knownCap);
        }
        if (component.cardinality() + sep.cardinality() <= k + 1 &&
                g.isClique(component)) {
            return component.unionWith(sep);
        }
        int v0 = component.nextSetBit(0);

        Iterable<XBitSet> candidates = sieve[v0].get(component, sep);
        for (XBitSet cand : candidates) {
            XBitSet candSep = g.neighborSet(cand);
            if (null != knownCap && sep.isSubset(knownCap)) {
                System.out.println(indent(component) + "cand = " + cand + ", candSep = " + candSep);
            }
            if (sep.isSubset(candSep)) {
                if (otherFullsAllFeasible(candSep, cand, component)) {
                    return candSep;
                } else {
                    continue;
                }
            }
            XBitSet union = sep.unionWith(candSep);


            XBitSet cap = tryUnion(component.subtract(cand).subtract(union), union, knownCap);
            if (null != knownCap && sep.isSubset(knownCap)) {
                System.out.println(indent(component) + "cap = " + cap);
            }
            if (null != cap) {
                return cap;
            }
        }
        if (null != knownCap && sep.isSubset(knownCap)) {
            System.out.println(indent(component) + "try adding " + v0 + " to the bag");
        }
        return tryUnion(component.removeBit(v0), sep.addBit(v0), knownCap);
    }

    private boolean otherFullsAllFeasible(XBitSet candSep, XBitSet cand, XBitSet component) {
        Collection<XBitSet> fulls = new ArrayList<>();
        Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(component.subtract(cand).subtract(candSep), candSep, fulls, nonFulls);
        for (XBitSet full : fulls) {
//      System.out.println("full " + full + " examined");
            if (null == this.feasiblesMap.get(full)) {
                return false;
            }
        }
        return true;
    }

    private XBitSet tryUnion(XBitSet scope, XBitSet union, XBitSet knownCap) {
        if (null != knownCap && union.isSubset(knownCap)) {
            System.out.println(indent(scope) + "tryUnion0 " +
                    scope + ", " + union);
        }
        ArrayList<XBitSet> fulls = new ArrayList<>();
        Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(scope, union, fulls, nonFulls);
        for (XBitSet compo : nonFulls) {
            if (null == this.feasiblesMap.get(compo)) {
                if (null != knownCap && union.isSubset(knownCap)) {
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
        if (2 <= fulls.size()) {
            for (XBitSet full : fulls) {
                if (null == this.feasiblesMap.get(full)) {
                    return null;
                }
            }
            return union;
        }
        if (union.cardinality() == k + 1) {
            return null;
        }
        XBitSet full = fulls.get(0);
        return findCap(full, union, knownCap);
    }

    private XBitSet findCapForRoot(XBitSet component, XBitSet sep, XBitSet capKnown) {
        if (null != capKnown && sep.isSubset(capKnown) &&
                capKnown.isSubset(component.unionWith(sep))) {
            System.out.println(indent(component) +
                    "compo:" + component + " and sep:" + sep +
                    " consistent with known cap " + capKnown);
        }
        if (component.cardinality() + sep.cardinality() <= k + 1 &&
                g.isClique(component)) {
            return component.unionWith(sep);
        }
        int v0 = smallestForRoot(component);

        ArrayList<XBitSet> candidates = sieveForRoot[v0].get(component, sep);

        for (XBitSet cand : candidates) {
            XBitSet candSep = g.neighborSet(cand);
            XBitSet union = sep.unionWith(candSep);


            XBitSet cap = tryUnionForRoot(component.subtract(cand).subtract(union), union, capKnown);
            if (null != cap) {
                return cap;
            }
        }
        return tryUnionForRoot(component.removeBit(v0), sep.addBit(v0), capKnown);
    }

    private XBitSet tryUnionForRoot(XBitSet scope, XBitSet union, XBitSet capKnown) {
        if (null != capKnown && union.isSubset(capKnown) &&
                capKnown.isSubset(scope.unionWith(union))) {
            System.out.println(indent(scope) + "tryUnionForRoot" +
                    ", scope:" + scope + " and union:" + union +
                    " consistent with known cap " + capKnown);
        }

        ArrayList<XBitSet> fulls = new ArrayList<>();
        ArrayList<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(scope, union, fulls, nonFulls);
        for (XBitSet compo : nonFulls) {
            if (null == this.feasiblesMap.get(compo)) {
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
        if (1 == fulls.size()) {
            fullToExtend = fulls.get(0);
        } else {
            for (XBitSet full : fulls) {
                if (null != this.feasiblesMap.get(full)) {
                    continue;
                }
                if (isSmall(full)) {
                    return null;
                } else {

                    fullToExtend = full;
                }
            }
            if (null == fullToExtend) {
                return union;
            }
        }
        if (union.cardinality() == k + 1) {
            return null;
        }
        return findCapForRoot(fullToExtend, union, capKnown);
    }

    private int fillTD(XBitSet bag, XBitSet component, TreeDecomposition td) {
        if (CONSTRUCT_TD) {
            System.out.println("fillTD: bag = " + bag);
            System.out.println(" component = " + component);
        }
        int r = td.addBag(bag.toArray());
        if (bag.cardinality() > td.width + 1) {
            td.width = bag.cardinality() - 1;
        }
        Iterable<XBitSet> components = g.componentsOf(component.subtract(bag));
        for (XBitSet compo : components) {
            XBitSet cap = feasiblesMap.get(compo);
            int b = fillTD(cap, compo, td);
            td.addEdge(r, b);
        }
        return r;
    }

    private String indent(XBitSet compo) {
        return spaces((g.n - compo.cardinality()) * LINE_LENGTH / g.n);
    }
}

