package io.github.twalgor.ulb;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;
import io.github.twalgor.sieve.SubblockSieve;

import java.util.*;

public class SemiPIDConstr {
    private static final boolean VERBOSE = false;
    private final Graph g;
    private final Graph cg;
    private int width;
    private Map<XBitSet, XBitSet> feasiblesMap;
    private List<XBitSet> minSeparateds;

    private SubblockSieve[] sieve;

    public SemiPIDConstr(Graph g, Graph cg) {
        this.g = g;
        this.cg = cg;

        if (VERBOSE) {
            System.out.println("n " + g.n + " g.m " + g.numberOfEdges() + " constraint.m " + cg.numberOfEdges());
        }
    }

    public void decideWidth() {
        MinSepsConstrained msc = new MinSepsConstrained(g, cg);
        msc.generate();
        Set<XBitSet> minSeps = msc.minSeps;

        if (VERBOSE) {
            System.out.println(minSeps.size() + " minSeps");
        }

        minSeparateds = new ArrayList<>();

        for (XBitSet sep : minSeps) {
            List<XBitSet> fulls = g.fullComponents(sep);

            minSeparateds.addAll(fulls);
        }
        minSeparateds.add(g.all);

        minSeparateds.sort(XBitSet.cardinalityComparator);

        for (width = g.minDegree(); width < g.n; width++) {
            dp();
            if (null != this.feasiblesMap.get(this.g.all)) {
                return;
            }
        }
    }

    private void dp() {
        feasiblesMap = new HashMap<>();

        sieve = new SubblockSieve[g.n];
        for (int v = 0; v < g.n; v++) {
            sieve[v] = new SubblockSieve(g, width + 1);
        }

        for (XBitSet component : minSeparateds) {
            XBitSet sep = g.neighborSet(component);
            if (sep.cardinality() > width) {
                continue;
            }
            XBitSet cap = feasiblesMap.get(component);
            if (null != cap) {
                sieve[component.nextSetBit(0)].add(component, cap);
                continue;
            }
            cap = findCap(component, sep);

            if (null != cap) {
                feasiblesMap.put(component, cap);
                sieve[component.nextSetBit(0)].add(component, sep);
            }
        }
        this.feasiblesMap.get(this.g.all);
    }

    public Set<XBitSet> usefulPMCs() {
        Set<XBitSet> pmcs = new HashSet<>();
        for (XBitSet cap : feasiblesMap.values()) {

            if (g.isCliquish(cap)) {
                pmcs.add(cap);
            } else {
                pmcs.addAll(g.localPMCs(cap));
            }
        }
        return pmcs;
    }


    private XBitSet findCap(XBitSet component, XBitSet sep) {

        XBitSet closure = component.unionWith(sep);
        if (closure.cardinality() <= width + 1 &&
                g.isClique(component) &&
                1 == this.g.fullComponents(sep).size()) {
            return component.unionWith(sep);
        }
        int v0 = component.nextSetBit(0);

        Iterable<XBitSet> candidates = sieve[v0].get(component, sep);
//    System.out.println(candidates.size() + " candidates");
        for (XBitSet cand : candidates) {

            XBitSet candSep = g.neighborSet(cand);

            XBitSet union = sep.unionWith(candSep);
            if (!cg.isClique(union)) {
//        System.out.println("not clique " + union);
                continue;
            }


            XBitSet cap = tryUnion(component.subtract(cand).subtract(union), union);
            if (null != cap) {
                return cap;
            }
        }
        if (sep.isSubset(cg.neighborSet[v0])) {
            return tryUnion(component.removeBit(v0), sep.addBit(v0));
        }
        return null;
    }

    private XBitSet tryUnion(XBitSet scope, XBitSet union) {
        Collection<XBitSet> fulls = new ArrayList<>();
        Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(scope, union, fulls, nonFulls);
        for (XBitSet compo : nonFulls) {
//      System.out.println(feasiblesMap.get(compo) + ": " + compo);
            if (null == this.feasiblesMap.get(compo)) {
                return null;
            }
        }
        if (fulls.isEmpty()) {
            if (g.isWellSeparating(union)) {
                return union;
            } else {
                return null;
            }
        }
        if (union.cardinality() == width + 1) {
            return null;
        }

        for (XBitSet full : fulls) {
            if (allOthersFeasible(fulls, full)) {
                XBitSet cap = findCap(full, union);
                if (null != cap) {
                    return cap;
                }
            }
        }
        return null;
    }

    private boolean allOthersFeasible(Iterable<? extends XBitSet> components, XBitSet component) {
        for (XBitSet compo : components) {
            if (compo == component) {
                continue;
            }
            if (null == this.feasiblesMap.get(compo)) {
                return false;
            }
        }
        return true;
    }

}

