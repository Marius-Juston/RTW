package io.github.twalgor.main;

import io.github.twalgor.common.*;
import io.github.twalgor.greedy.MMAF;
import io.github.twalgor.recursive.ContractionRecursive;
import io.github.twalgor.safesep.RootedMinorBoundedDepthBacktrack;
import io.github.twalgor.safesep.SafeSepDecomposition;

import java.io.File;
import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.PrintStream;
import java.util.Arrays;
import java.util.Calendar;
import java.util.Date;

class Main {
    private Main() {
    }

    private static void solve(final String name, final String graphPath, final String certPath) {
        final Calendar cl = Calendar.getInstance();
        final Date date;

        date = cl.getTime();
        System.out.println(date);

        final File graphDir = new File(graphPath);
        final File graphFile = new File(graphDir, name + ".gr");

        final Graph g = Graph.readGraph(graphFile);
        System.out.println(name + " n " + g.n);

        final long t0 = System.currentTimeMillis();
        final SafeSepDecomposition ssd = new SafeSepDecomposition(g);
        final TreeDecomposition std = ssd.decomposeSafe();

        final Integer[] bx = new Integer[std.nb];
        for (int b = 1; b <= std.nb; b++) {
            bx[b - 1] = b;
        }

        Arrays.sort(bx, (b1, b2) -> -(std.bags[b1].length - std.bags[b2].length));
        final Graph tr = g.copy();
        int twMax = 0;
        int bxMax = 0;
        LocalGraph lgMax = null;
        ContractionRecursive crMax = null;
        for (int i = 0; i < bx.length; i++) {
            final LocalGraph lg = new LocalGraph(g, std.bagAt(bx[i]));
            if (i > 0) {
                final Graph f = lg.h.copy();
                final MMAF mmaf = new MMAF(f);
                mmaf.triangulate();
                if (mmaf.width <= twMax) {
                    final Chordal chordal = new Chordal(f);
                    for (final XBitSet clique : chordal.maximalCliques()) {
                        tr.fill(clique.convert(lg.inv));
                    }
                    continue;
                }
            }
            final ContractionRecursive cr = new ContractionRecursive(lg.h);
            final TreeDecomposition td = cr.decompose();
            for (final XBitSet bag : td.setOfBags()) {
                final XBitSet bag1 = bag.convert(lg.inv);
                assert g.isPMC(bag1);
                tr.fill(bag1);
            }
            if (td.width > twMax) {
                twMax = td.width;
                bxMax = bx[i];
                crMax = cr;
                lgMax = lg;
            }
        }

        final TreeDecomposition td = Chordal.chordalToTD(tr);
        td.g = g;

        final Minor minor0 = localizingMinor(std, bxMax, lgMax);
        final Minor minor = crMax.obs.composeWith(minor0);
        final long t = System.currentTimeMillis();
        System.out.println("certificates computed " + (t - t0) + " millisecs");

        td.validate();

        final File certDir = new File(certPath);
        certDir.mkdirs();

        final File certFile = new File(certDir, name + ".twc");

        try {
            final PrintStream ps = new PrintStream(new FileOutputStream(certFile, false));
            ps.println("c treewidth certificate " + name +
                    " n " + g.n + " m " + g.numberOfEdges() + " graphpath " + graphPath);
            printParams(ps);
            ps.println("c width " + td.width + " time(ms) " + (t - t0));
            ps.println("s nbags " + td.nb);
            for (int b = 1; b <= td.nb; b++) {
                ps.print("b " + b);
                for (final int i : td.bags[b]) {
                    ps.print(" " + (i + 1));
                }
                ps.println();
            }
            for (final Edge e : td.toTree().edgeList()) {
                ps.println(e.u + " " + e.v);
            }
            ps.println("s ncomponents " + minor.components.length);
            for (int i = 0; i < minor.components.length; i++) {
                ps.print((i + 1));
                for (final int v : minor.components[i].toArray()) {
                    ps.print(" " + (v + 1));
                }
                ps.println();
            }

        } catch (final FileNotFoundException e) {
            e.printStackTrace();
        }

    }

    private static void printParams(final PrintStream ps) {
        ps.print("c ");
        ps.print(" UNIT_BUDGET_UB " + ContractionRecursive.UNIT_BUDGET_UB);
        ps.print(" N_CONDUCIVES_RATIO " + ContractionRecursive.N_CONDUCIVES_RATIO);
        ps.println();
    }

    private static Minor localizingMinor(final TreeDecomposition std, final int b, final LocalGraph lg) {
        final XBitSet[] ca = new XBitSet[lg.h.n];
        for (int i = 0; i < ca.length; i++) {
            ca[i] = new XBitSet(new int[]{lg.inv[i]});
        }

        final Graph g = std.g;
        final XBitSet bag = std.bagAt(b);
        final Iterable<XBitSet> components = g.separatedComponents(bag);
        for (final XBitSet compo : components) {
            final XBitSet sep = g.neighborSet(compo);
            final Subgraph sub = new Subgraph(g, sep.unionWith(compo));
            final XBitSet root = sep.convert(sub.conv);
            final RootedMinorBoundedDepthBacktrack rmbdb =
                    new RootedMinorBoundedDepthBacktrack(sub.h, root);
            final boolean cliqueMinorFound = rmbdb.hasCliqueMinor();
            assert cliqueMinorFound;
            final Minor rMinor = rmbdb.rMinor;
            for (final XBitSet c : rMinor.components) {
                final XBitSet intersect = c.intersectWith(root);
                assert intersect.cardinality() == 1;
                final int v = intersect.nextSetBit(0);
                final int w = sub.inv[v];
                ca[lg.conv[w]].or(c.convert(sub.inv));
            }
        }

        return new Minor(g, ca);
    }

    public static void main(String[] args) {
        if (args.length == 0) {
            final String name = "Promedus_27_15";
            args = new String[]{
                    name,
                    "..\\instance\\PACE2017bonus_gr",
                    "twcert\\PACE2017bonus_gr"
            };
        }
        assert args.length >= 3;
        solve(args[0], args[1], args[2]);
    }
}
