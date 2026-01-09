package io.github.twalgor.heap;

import java.util.Arrays;
import java.util.Collection;
import java.util.HashSet;

public class Heap {
    public Queueable[] h;
    private int n;

    public Heap(final int s) {
        h = new Queueable[s];
        n = 0;
    }

    public boolean isEmpty() {
        return n == 0;
    }

    public void add(final Queueable x) {
        if (n == h.length) {
            h = Arrays.copyOf(h, n << 1);
        }
        h[n] = x;
        x.setHeapIndex(n);
        n++;
//    System.out.println("n incremented to " + n + " in heap");
        promote(n - 1);
        assert hasIntegrity();
    }

    public Queueable removeMin() {
        assert n >= 1;
        final Queueable removed = h[0];
//    System.out.println("heap removing " + removed);
        n--;
//    System.out.println("n decremented to " + n + " in heap");
        h[0] = h[n];
        h[0].setHeapIndex(0);
        demote(0);
        removed.setHeapIndex(-1);
        assert hasIntegrity();
        return removed;
    }

    public void remove(final Queueable x) {
        assert n > 0;
        final int i = x.getHeapIndex();
        assert h[i].equals(x) : h[i] + " : " + x;
        assert i < n;
        n--;
//    System.out.println("n decremented to " + n + " in heap");
        h[i] = h[n];
        h[i].setHeapIndex(i);
        if (h[i].compareTo(x) < 0) {
            promote(i);
        } else {
            demote(i);
        }
        x.setHeapIndex(-1);
        assert hasIntegrity();
    }

    private void promote(final int i) {
//    System.out.println("promoting " + i + ": " + h[i]);
        if (i == 0) {
            return;
        }
        final int p = (i + 1) / 2 - 1;
        if (h[i].compareTo(h[p]) < 0) {
            final Queueable x = h[i];
            h[i] = h[p];
            h[p] = x;
            h[i].setHeapIndex(i);
            h[p].setHeapIndex(p);
            promote(p);
        }
    }

    private void demote(final int i) {
        if ((i + 1) << 1 > n) {
            return;
        }
        int c = ((i + 1) << 1) - 1;
        if (c + 1 < n && h[c + 1].compareTo(h[c]) < 0) {
            c++;
        }

        if (h[c].compareTo(h[i]) < 0) {
            final Queueable x = h[i];
            h[i] = h[c];
            h[c] = x;
            h[i].setHeapIndex(i);
            h[c].setHeapIndex(c);
            demote(c);
        }
    }

    private boolean hasIntegrity() {
        final Collection<Queueable> set = new HashSet<>();
        for (int i = 0; i < n; i++) {
            assert !set.contains(h[i]) : "duplicate " + h[i];
            set.add(h[i]);
        }
        for (int i = 0; i < n; i++) {
            assert h[i] != null : i;
            assert h[i].getHeapIndex() == i : i + ":" + h[i].getHeapIndex();
            final int j = ((i + 1) << 1) - 1;
            if (j < n) {
                assert h[j] != null : j;
                assert h[i].compareTo(h[j]) <= 0 : i + ":" + h[i] + ">" + j + ":" + h[j] +
                        ", " + h[i].compareTo(h[j]);
            }
            if (j + 1 < n) {
                assert h[j + 1] != null : (j + 1);
                assert h[i].compareTo(h[j + 1]) <= 0 :
                        i + ":" + h[i] + ">" + (j - 1) + ":" + h[j - 1];
            }
        }
        return true;
    }

}
