package io.github.twalgor.sieve;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;

import java.io.FileNotFoundException;
import java.io.FileOutputStream;
import java.io.PrintStream;
import java.util.*;


public class SubblockSieve {
    private static final String sieveSequencePath = "sieveSequence2";
    private static final int NODE_SIZE = 20000;
    //  private static boolean VERIFY = true;
    private static final boolean VERIFY = false;
    //  private static boolean DEBUG = true;
    private static final boolean DEBUG = false;
    //  static boolean saveSieveSeq = false;
    private static final boolean saveSieveSeq = true;
    private final int[] typeLength = {Byte.BYTES, Short.BYTES, Integer.BYTES, Long.BYTES, 0};
    private final Graph g;
    private final int depth;
    // note that this width is exactly the total width bound
    // on the union of the scope and the component retrieved,
    // unlike previous versions where width + 1 is allowed.
    private final int width;
    private final Node[] root;
    private Map<XBitSet, XBitSet> sieved;
    private List<XBitSet> sieveSequence;
    private PrintStream ssStream;

    public SubblockSieve(Graph g, int width) {
//    System.out.println("n = " + n);
        this.g = g;
        int n = g.n;
        depth = (n - 1) / 8 + 1;
        this.width = width;
        if (VERIFY) {
            sieved = new HashMap<>();
            sieveSequence = new ArrayList<>();
            try {
                ssStream = new PrintStream(new FileOutputStream(sieveSequencePath));
                ssStream.close();

            } catch (FileNotFoundException e) {
                // TODO Auto-generated catch block
                e.printStackTrace();
            }
        }
        root = new Node[width + 1];
        if (DEBUG) {
            System.out.println("Subblock sieve created for n = " + n + ", width = " + width);
        }
    }

    private static String ascendingBynary(long s, int n) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < n; i++) {
            if (0L == (s & 1L)) sb.append("0");
            else sb.append("1");
            s = s >> 1;
        }
        return sb.toString();
    }

    private static String ascendingBynary(int s, int n) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < n; i++) {
            if (0 == (s & 1)) sb.append("0");
            else sb.append("1");
            s = s >> 1;
        }
        return sb.toString();
    }

    public void add(XBitSet component, XBitSet neighbors) {
        if (VERIFY) {
            sieved.put(component, neighbors);
            sieveSequence.add(component);
        }
        XBitSet closure = component.unionWith(neighbors);
        int nn = neighbors.cardinality();
        if (null != this.root[nn]) {
            root[nn].add(closure.toByteArray(), component);
        } else {
            root[nn] = newEntry(0, closure.toByteArray(), component);
        }
        if (DEBUG) {
            System.out.println("added, wdith = " + nn + ": " + component + ", " + neighbors);
            root[nn].dump("");
        }
    }

    private Node newEntry(int d, byte[] closureBytes,
                          XBitSet component) {
        if (d == depth) {
            Node result = new Node(d, NodeType.LEAF, null, null);
            result.component = component;
            return result;
        }
        int length;
        NodeType type;
        if (Long.BYTES <= this.depth - d) {
            type = NodeType.LONG;
            length = Long.BYTES;
        } else if (Integer.BYTES <= this.depth - d) {
            type = NodeType.INT;
            length = Integer.BYTES;
        } else if (Short.BYTES <= this.depth - d) {
            type = NodeType.SHORT;
            length = Short.BYTES;
        } else {
            type = NodeType.BYTE;
            length = 1;
        }
        long label = 0L;
        for (int i = length - 1; 0 <= i; i--) {
            label = label << 8;
            if (d + i < closureBytes.length) {
                label = label | closureBytes[d + i] & 0xffL;
            }
        }

        Object labels = null;

        switch (type) {
            case BYTE:
                labels = new byte[]{(byte) (label & 0xffL)};
                break;
            case SHORT:
                labels = new short[]{(short) (label & 0xffffL)};
                break;
            case INT:
                labels = new int[]{(int) (label)};
                break;
            case LONG:
                labels = new long[]{label};
                break;
            default:
                break;
        }

        return new Node(d, type, labels, new Node[]{
                newEntry(d + length, closureBytes, component)});
    }

    public ArrayList<XBitSet> get(XBitSet scope, XBitSet neighbors) {
        ArrayList<XBitSet> result = new ArrayList<>();
        for (int nn = 1; nn <= width; nn++) {
            if (null != this.root[nn]) {
                root[nn].get(scope.unionWith(neighbors).toByteArray(),
                        neighbors.toByteArray(), nn, scope,
                        result);
            }
        }
        if (VERIFY) {
            Collection<XBitSet> rSet = new HashSet<>(result);
            Collection<XBitSet> correct = new HashSet<>();
            for (Map.Entry<XBitSet, XBitSet> entry : sieved.entrySet()) {
                XBitSet component = entry.getKey();
                if (component.isSubset(scope) &&
                        neighbors.unionWith(entry.getValue()).cardinality() <= width) {
                    correct.add(component);
                }
            }
            for (XBitSet component : correct) {
                if (!rSet.contains(component)) {
                    XBitSet sep = g.neighborSet(component);
                    System.out.println("missing " + component + ", sep = " + sep);
                    System.out.println(" for get(" + scope + ", " + neighbors + ")");
                    System.out.println(" union sep = " + sep.unionWith(scope));
                    if (saveSieveSeq) {
                        System.out.println("sieve sequece is written to file:" + sieveSequencePath);
                        try {
                            ssStream = new PrintStream(new FileOutputStream(sieveSequencePath));
                        } catch (FileNotFoundException e) {
                            e.printStackTrace();
                        }
                        ssStream.println(sieveSequence.size());
                        for (XBitSet c : sieveSequence) {
                            ssStream.println(c);
                        }
                        ssStream.close();
                    }
//

                }
            }
            for (XBitSet component : rSet) {
                if (!correct.contains(component)) {
                    System.out.println("extra " + component +
                            "(" + g.neighborSet(component) + ")" +
                            ", for get(" + scope + ", " + neighbors + ")");
                }
            }
            //        dump();
        }
        return result;
    }

    enum NodeType {
        BYTE, SHORT, INT, LONG, LEAF
    }

    class Node {
        final int d;
        NodeType type;
        Object labels;
        Node[] children;
        XBitSet component;

        Node(int d, NodeType type, Object labels, Node[] children) {
            this.d = d;
            this.type = type;
            this.labels = labels;
            this.children = children;
        }

        void add(byte[] closureBytes, XBitSet component) {
            switch (type) {
                case BYTE: {
                    byte[] bytes = (byte[]) labels;
                    byte b = 0;
                    if (d < closureBytes.length) {
                        b = closureBytes[d];
                    }
                    int i = Arrays.binarySearch(bytes, b);
                    if (0 <= i) {
                        children[i].add(closureBytes, component);
                    } else {
                        i = -i - 1;
                        byte[] tmp = new byte[bytes.length + 1];
                        System.arraycopy(bytes, 0, tmp, 0, i);
                        System.arraycopy(bytes, i, tmp, i + 1, bytes.length - i);
                        tmp[i] = b;
                        labels = tmp;
                        Node[] ctmp = new Node[children.length + 1];
                        System.arraycopy(children, 0, ctmp, 0, i);
                        System.arraycopy(children, i, ctmp, i + 1, children.length - i);
                        ctmp[i] = newEntry(d + 1, closureBytes, component);
                        children = ctmp;
                    }
                    break;
                }
                case SHORT: {
                    short label = 0;
                    for (int j = Short.BYTES - 1; 0 <= j; j--) {
                        label = (short) (0xffff & (label << 8));
                        if (d + j < closureBytes.length) {
                            label = (short) (label | closureBytes[d + j] & 0xff);
                        }
                    }

                    short[] shorts = (short[]) labels;
                    int i = Arrays.binarySearch(shorts, label);
                    if (0 <= i) {
                        children[i].add(closureBytes, component);
                    } else {
                        i = -i - 1;
                        short[] tmp = new short[shorts.length + 1];
                        System.arraycopy(shorts, 0, tmp, 0, i);
                        System.arraycopy(shorts, i, tmp, i + 1, shorts.length - i);
                        tmp[i] = label;
                        labels = shorts = tmp;
                        Node[] ctmp = new Node[children.length + 1];
                        System.arraycopy(children, 0, ctmp, 0, i);
                        System.arraycopy(children, i, ctmp, i + 1, children.length - i);
                        ctmp[i] = newEntry(d + Short.BYTES, closureBytes, component);
                        children = ctmp;
                        if (NODE_SIZE < shorts.length) {
                            splitShort();
                        }
                    }
                    break;
                }
                case INT: {
                    int label = 0;
                    for (int j = Integer.BYTES - 1; 0 <= j; j--) {
                        label = label << 8;
                        if (d + j < closureBytes.length) {
                            label |= closureBytes[d + j] & 0xff;
                        }
                    }
                    int[] ints = (int[]) labels;
                    int i = Arrays.binarySearch(ints, label);
                    if (0 <= i) {
                        children[i].add(closureBytes, component);
                    } else {
                        i = -i - 1;
                        int[] tmp = new int[ints.length + 1];
                        System.arraycopy(ints, 0, tmp, 0, i);
                        System.arraycopy(ints, i, tmp, i + 1, ints.length - i);
                        tmp[i] = label;
                        labels = ints = tmp;
                        Node[] ctmp = new Node[children.length + 1];
                        System.arraycopy(children, 0, ctmp, 0, i);
                        System.arraycopy(children, i, ctmp, i + 1, children.length - i);
                        ctmp[i] = newEntry(d + Integer.BYTES, closureBytes, component);
                        children = ctmp;
                        if (NODE_SIZE < ints.length) {
                            splitInt();
                        }
                    }
                    break;
                }
                case LONG: {
                    long label = 0L;
                    for (int j = Long.BYTES - 1; 0 <= j; j--) {
                        label = label << 8;
                        if (d + j < closureBytes.length) {
                            label = label | closureBytes[d + j] & 0xffL;
                        }
                    }
                    long[] longs = (long[]) labels;
                    int i = Arrays.binarySearch(longs, label);
                    if (0 <= i) {
                        children[i].add(closureBytes, component);
                    } else {
                        i = -i - 1;
                        long[] tmp = new long[longs.length + 1];
                        System.arraycopy(longs, 0, tmp, 0, i);
                        System.arraycopy(longs, i, tmp, i + 1, longs.length - i);
                        tmp[i] = label;
                        labels = longs = tmp;
                        Node[] ctmp = new Node[children.length + 1];
                        System.arraycopy(children, 0, ctmp, 0, i);
                        System.arraycopy(children, i, ctmp, i + 1, children.length - i);
                        ctmp[i] = newEntry(d + Long.BYTES, closureBytes, component);
                        children = ctmp;
                        if (NODE_SIZE < longs.length) {
                            splitLong();
                        }

                    }
                    break;
                }
                case LEAF:
                    break;
            }
        }

        void splitShort() {
            short[] shorts = (short[]) labels;
            byte[] bytes = new byte[shorts.length];
            Node[] newChildren = new Node[shorts.length];
            int k = 0;
            int s = 0;
            while (s < shorts.length) {
                byte b = (byte) (shorts[s] & 0xff);
                int m = s + 1;
                while (m < shorts.length &&
                        (byte) (shorts[m] & 0xff) == b) m++;
                byte[] cBytes = new byte[m - s];
                Node[] cChildren = new Node[m - s];
                for (int i = 0; i < m - s; i++) {
                    cBytes[i] = (byte) ((shorts[s + i] >> 8) & 0xff);
                    cChildren[i] = children[s + i];
                }
                type = NodeType.BYTE;
                bytes[k] = b;
                newChildren[k] = new Node(d + Byte.BYTES, NodeType.BYTE, cBytes, cChildren);
                k++;
                s = m;
            }
            labels = Arrays.copyOf(bytes, k);
            children = Arrays.copyOf(newChildren, k);
        }

        void splitInt() {
            int[] ints = (int[]) labels;
            short[] shorts = new short[ints.length];
            Node[] newChildren = new Node[ints.length];
            int k = 0;
            int s = 0;
            while (s < ints.length) {
                short b = (short) (ints[s] & 0xffff);
                int m = s + 1;
                while (m < ints.length &&
                        (short) (ints[m] & 0xffff) == b) m++;
                short[] cShorts = new short[m - s];
                Node[] cChildren = new Node[m - s];
                for (int i = 0; i < m - s; i++) {
                    cShorts[i] = (short) ((ints[s + i] >> 16) & 0xffff);
                    cChildren[i] = children[s + i];
                }
                shorts[k] = b;
                newChildren[k] = new Node(d + Short.BYTES, NodeType.SHORT, cShorts, cChildren);
                k++;
                s = m;
            }
            type = NodeType.SHORT;
            labels = Arrays.copyOf(shorts, k);
            children = Arrays.copyOf(newChildren, k);
        }

        void splitLong() {
            long[] longs = (long[]) labels;
            int[] ints = new int[longs.length];
            Node[] newChildren = new Node[longs.length];
            int k = 0;
            int s = 0;
            while (s < longs.length) {
                int b = (int) (longs[s]);
                int m = s + 1;
                while (m < longs.length &&
                        (int) (longs[m] & 0xffffL) == b) m++;
                int[] cInts = new int[m - s];
                Node[] cChildren = new Node[m - s];
                for (int i = 0; i < m - s; i++) {
                    cInts[i] = (int) ((longs[s + i] >> 32));
                    cChildren[i] = children[s + i];
                }
                ints[k] = b;
                newChildren[k] = new Node(d + Integer.BYTES, NodeType.INT, cInts, cChildren);
                k++;
                s = m;
            }
            type = NodeType.INT;
            labels = Arrays.copyOf(ints, k);
            children = Arrays.copyOf(newChildren, k);
        }

        void get(byte[] closureBytes, byte[] neighbBytes, int nNeighb,
                 XBitSet scope, ArrayList<XBitSet> result) {
            if (NodeType.LEAF == this.type) {
                if (component.isSubset(scope)) {
                    result.add(component);
                }
                return;
            }

            if (NodeType.BYTE == this.type) {
                byte[] bytes = (byte[]) labels;
                byte cl = 0;
                if (d < closureBytes.length) {
                    cl = closureBytes[d];
                }
                byte nb = 0;
                if (d < neighbBytes.length) {
                    nb = neighbBytes[d];
                }

                for (int i = 0; i < bytes.length; i++) {
                    if (0 == ((bytes[i] & ~cl) & 0xff)) {
                        int extraNeighbs = (nb & ~bytes[i]) & 0xff;
                        int nExtra = Integer.bitCount(extraNeighbs);
                        if (nNeighb + nExtra <= width) {
                            children[i].get(closureBytes, neighbBytes, nNeighb + nExtra,
                                    scope, result);
                        }
                    }
                }
                return;
            }

            int length = typeLength[type.ordinal()];

            long label = 0L;
            long neighb = 0L;
            for (int i = length - 1; 0 <= i; i--) {
                label = label << 8;
                if (d + i < closureBytes.length) {
                    label = label | closureBytes[d + i] & 0xffL;
                }
                neighb = neighb << 8;
                if (d + i < neighbBytes.length) {
                    neighb = neighb | neighbBytes[d + i] & 0xffL;
                }
            }

            switch (type) {
                case SHORT: {
                    short cl = (short) (0xffffL & label);
                    short nb = (short) (0xffffL & neighb);

                    short[] shorts = (short[]) labels;
                    for (int i = 0; i < shorts.length; i++) {
                        if (0 == ((shorts[i] & ~cl) & 0xffff)) {
                            int extraNeighbs = (nb & ~shorts[i]) & 0xffff;
                            int nExtra = Integer.bitCount(extraNeighbs);
                            if (nNeighb + nExtra <= width) {
                                children[i].get(closureBytes, neighbBytes, nNeighb + nExtra,
                                        scope, result);
                            }
                        }
                    }
                    break;
                }
                case INT: {
                    int cl = (int) (label);
                    int nb = (int) (neighb);

                    int[] ints = (int[]) labels;
                    for (int i = 0; i < ints.length; i++) {
                        if (0 == (ints[i] & ~cl)) {
                            int extraNeighbs = (nb & ~ints[i]);
                            int nExtra = Integer.bitCount(extraNeighbs);
                            if (nNeighb + nExtra <= width) {
                                children[i].get(closureBytes, neighbBytes, nNeighb + nExtra,
                                        scope, result);
                            }
                        }
                    }
                    break;
                }
                case LONG: {
                    long[] longs = (long[]) labels;
                    for (int i = 0; i < longs.length; i++) {
                        if (0L == (longs[i] & ~label)) {
                            long extraNeighbs = neighb & ~longs[i];
                            int nExtra = Long.bitCount(extraNeighbs);
                            if (nNeighb + nExtra <= width) {
                                children[i].get(closureBytes, neighbBytes, nNeighb + nExtra,
                                        scope, result);
                            }
                        }
                    }
                    break;
                }
            }
        }

        void dump(String indent) {
            System.out.print(indent + d + " " + type);
            switch (type) {
                case BYTE: {
                    System.out.println();
                    byte[] bytes = (byte[]) labels;
                    for (int i = 0; i < bytes.length; i++) {
                        System.out.println(indent + ascendingBynary(bytes[i], 8));
                        children[i].dump(indent + " ");
                    }
                    break;
                }
                case SHORT: {
                    System.out.println();
                    short[] shorts = (short[]) labels;
                    for (int i = 0; i < shorts.length; i++) {
                        System.out.println(indent + ascendingBynary(shorts[i], 16));
                        children[i].dump(indent + " ");
                    }
                    break;
                }
                case INT: {
                    System.out.println();
                    int[] ints = (int[]) labels;
                    for (int i = 0; i < ints.length; i++) {
                        System.out.println(indent + ascendingBynary(ints[i], 32));
                        children[i].dump(indent + " ");
                    }
                    break;
                }
                case LONG: {
                    System.out.println();
                    long[] longs = (long[]) labels;
                    for (int i = 0; i < longs.length; i++) {
                        System.out.println(indent + ascendingBynary(longs[i], 64));
                        children[i].dump(indent + " ");
                    }
                    break;
                }
                case LEAF: {
                    System.out.println(" " + component);
                }
            }
        }
    }
}