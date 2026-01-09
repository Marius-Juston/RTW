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

    private static void solve(String name, String graphPath, String certPath) {
        Calendar cl = Calendar.getInstance();
        Date date;

        date = cl.getTime();
        System.out.println(date);

        File graphDir = new File(graphPath);
        File graphFile = new File(graphDir, name + ".gr");

        Graph g = Graph.readGraph(graphFile);
        System.out.println(name + " n " + g.n);

        long t0 = System.currentTimeMillis();
        SafeSepDecomposition ssd = new SafeSepDecomposition(g);
        TreeDecomposition std = ssd.decomposeSafe();

        Integer[] bx = new Integer[std.nb];
        for (int b = 1; b <= std.nb; b++) {
            bx[b - 1] = b;
        }

        Arrays.sort(bx, (b1, b2) -> -(std.bags[b1].length - std.bags[b2].length));
        Graph tr = g.copy();
        int twMax = 0;
        int bxMax = 0;
        LocalGraph lgMax = null;
        ContractionRecursive crMax = null;
        for (int i = 0; i < bx.length; i++) {
            LocalGraph lg = new LocalGraph(g, std.bagAt(bx[i]));
            if (0 < i) {
                Graph f = lg.h.copy();
                MMAF mmaf = new MMAF(f);
                mmaf.triangulate();
                if (mmaf.width <= twMax) {
                    Chordal chordal = new Chordal(f);
                    for (XBitSet clique : chordal.maximalCliques()) {
                        tr.fill(clique.convert(lg.inv));
                    }
                    continue;
                }
            }
            ContractionRecursive cr = new ContractionRecursive(lg.h);
            TreeDecomposition td = cr.decompose();
            for (XBitSet bag : td.setOfBags()) {
                XBitSet bag1 = bag.convert(lg.inv);

                tr.fill(bag1);
            }
            if (td.width > twMax) {
                twMax = td.width;
                bxMax = bx[i];
                crMax = cr;
                lgMax = lg;
            }
        }

        TreeDecomposition td = Chordal.chordalToTD(tr);
        td.g = g;

        Minor minor0 = localizingMinor(std, bxMax, lgMax);
        Minor minor = crMax.obs.composeWith(minor0);
        long t = System.currentTimeMillis();
        System.out.println("certificates computed " + (t - t0) + " millisecs");

        td.validate();

        File certDir = new File(certPath);
        certDir.mkdirs();

        File certFile = new File(certDir, name + ".twc");

        try {
            PrintStream ps = new PrintStream(new FileOutputStream(certFile, false));
            ps.println("c treewidth certificate " + name +
                    " n " + g.n + " m " + g.numberOfEdges() + " graphpath " + graphPath);
            printParams(ps);
            ps.println("c width " + td.width + " time(ms) " + (t - t0));
            ps.println("s nbags " + td.nb);
            for (int b = 1; b <= td.nb; b++) {
                ps.print("b " + b);
                for (int i : td.bags[b]) {
                    ps.print(" " + (i + 1));
                }
                ps.println();
            }
            for (Edge e : td.toTree().edgeList()) {
                ps.println(e.u + " " + e.v);
            }
            ps.println("s ncomponents " + minor.components.length);
            for (int i = 0; i < minor.components.length; i++) {
                ps.print((i + 1));
                for (int v : minor.components[i].toArray()) {
                    ps.print(" " + (v + 1));
                }
                ps.println();
            }

        } catch (FileNotFoundException e) {
            e.printStackTrace();
        }

    }

    private static void printParams(PrintStream ps) {
        ps.print("c ");
        ps.print(" UNIT_BUDGET_UB " + ContractionRecursive.UNIT_BUDGET_UB);
        ps.print(" N_CONDUCIVES_RATIO " + ContractionRecursive.N_CONDUCIVES_RATIO);
        ps.println();
    }

    private static Minor localizingMinor(TreeDecomposition std, int b, LocalGraph lg) {
        XBitSet[] ca = new XBitSet[lg.h.n];
        for (int i = 0; i < ca.length; i++) {
            ca[i] = new XBitSet(new int[]{lg.inv[i]});
        }

        Graph g = std.g;
        XBitSet bag = std.bagAt(b);
        Iterable<XBitSet> components = g.separatedComponents(bag);
        for (XBitSet compo : components) {
            XBitSet sep = g.neighborSet(compo);
            Subgraph sub = new Subgraph(g, sep.unionWith(compo));
            XBitSet root = sep.convert(sub.conv);
            RootedMinorBoundedDepthBacktrack rmbdb =
                    new RootedMinorBoundedDepthBacktrack(sub.h, root);
            rmbdb.hasCliqueMinor();

            Minor rMinor = rmbdb.rMinor;
            for (XBitSet c : rMinor.components) {
                XBitSet intersect = c.intersectWith(root);

                int v = intersect.nextSetBit(0);
                int w = sub.inv[v];
                ca[lg.conv[w]].or(c.convert(sub.inv));
            }
        }

        return new Minor(g, ca);
    }

    public static void main(String[] args) {
        if (0 == args.length) {
            final String name = "Promedus_27_15";
            args = new String[]{
                    name,
                    "..\\instance\\PACE2017bonus_gr",
                    "twcert\\PACE2017bonus_gr"
            };
        }

        solve(args[0], args[1], args[2]);
    }
}
