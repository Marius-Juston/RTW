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

    public SemiPIDConstr(final Graph g, final Graph cg) {
        this.g = g;
        this.cg = cg;
        assert g.isConnected(g.all);
        if (VERBOSE) {
            System.out.println("n " + g.n + " g.m " + g.numberOfEdges() + " constraint.m " + cg.numberOfEdges());
        }
    }

    public void decideWidth() {
        final MinSepsConstrained msc = new MinSepsConstrained(g, cg);
        msc.generate();
        Set<XBitSet> minSeps = msc.minSeps;

        if (VERBOSE) {
            System.out.println(minSeps.size() + " minSeps");
        }

        minSeparateds = new ArrayList<>();

        for (final XBitSet sep : minSeps) {
            final List<XBitSet> fulls = g.fullComponents(sep);
            assert fulls.size() >= 2;
            minSeparateds.addAll(fulls);
        }
        minSeparateds.add(g.all);

        minSeparateds.sort(XBitSet.cardinalityComparator);

        for (width = g.minDegree(); width < g.n; width++) {
            dp();
            if (feasiblesMap.get(g.all) != null) {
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

        for (final XBitSet component : minSeparateds) {
            final XBitSet sep = g.neighborSet(component);
            if (sep.cardinality() > width) {
                continue;
            }
            XBitSet cap = feasiblesMap.get(component);
            if (cap != null) {
                sieve[component.nextSetBit(0)].add(component, cap);
                continue;
            }
            cap = findCap(component, sep);

            if (cap != null) {
                feasiblesMap.put(component, cap);
                sieve[component.nextSetBit(0)].add(component, sep);
            }
        }
        if (feasiblesMap.get(g.all) == null) {
        }
    }

    public Set<XBitSet> usefulPMCs() {
        final Set<XBitSet> pmcs = new HashSet<>();
        for (final XBitSet cap : feasiblesMap.values()) {
            assert g.isWellSeparating(cap);
            if (g.isCliquish(cap)) {
                pmcs.add(cap);
            } else {
                pmcs.addAll(g.localPMCs(cap));
            }
        }
        return pmcs;
    }


    private XBitSet findCap(final XBitSet component, final XBitSet sep) {

        final XBitSet closure = component.unionWith(sep);
        if (closure.cardinality() <= width + 1 &&
                g.isClique(component) &&
                g.fullComponents(sep).size() == 1) {
            return component.unionWith(sep);
        }
        final int v0 = component.nextSetBit(0);

        final Iterable<XBitSet> candidates = sieve[v0].get(component, sep);
//    System.out.println(candidates.size() + " candidates");
        for (final XBitSet cand : candidates) {
            assert feasiblesMap.get(cand) != null;
            final XBitSet candSep = g.neighborSet(cand);
            assert cg.isClique(candSep);
            final XBitSet union = sep.unionWith(candSep);
            if (!cg.isClique(union)) {
//        System.out.println("not clique " + union);
                continue;
            }
            assert union.cardinality() <= width + 1;

            final XBitSet cap = tryUnion(component.subtract(cand).subtract(union), union);
            if (cap != null) {
                return cap;
            }
        }
        if (sep.isSubset(cg.neighborSet[v0])) {
            return tryUnion(component.removeBit(v0), sep.addBit(v0));
        }
        return null;
    }

    private XBitSet tryUnion(final XBitSet scope, final XBitSet union) {
        final Collection<XBitSet> fulls = new ArrayList<>();
        final Collection<XBitSet> nonFulls = new ArrayList<>();
        g.listComponents(scope, union, fulls, nonFulls);
        for (final XBitSet compo : nonFulls) {
//      System.out.println(feasiblesMap.get(compo) + ": " + compo);
            if (feasiblesMap.get(compo) == null) {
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

        for (final XBitSet full : fulls) {
            if (allOthersFeasible(fulls, full)) {
                final XBitSet cap = findCap(full, union);
                if (cap != null) {
                    return cap;
                }
            }
        }
        return null;
    }

    private boolean allOthersFeasible(final Iterable<? extends XBitSet> components, final XBitSet component) {
        for (final XBitSet compo : components) {
            if (compo == component) {
                continue;
            }
            if (feasiblesMap.get(compo) == null) {
                return false;
            }
        }
        return true;
    }

}

