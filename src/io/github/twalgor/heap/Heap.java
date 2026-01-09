package io.github.twalgor.heap;

import java.util.Arrays;

public class Heap {
    public Queueable[] h;
    private int n;

    public Heap(int s) {
        h = new Queueable[s];
        n = 0;
    }

    public boolean isEmpty() {
        return 0 == this.n;
    }

    public void add(Queueable x) {
        if (n == h.length) {
            h = Arrays.copyOf(h, n << 1);
        }
        h[n] = x;
        x.setHeapIndex(n);
        n++;
//    System.out.println("n incremented to " + n + " in heap");
        promote(n - 1);

    }

    public Queueable removeMin() {

        Queueable removed = h[0];
//    System.out.println("heap removing " + removed);
        n--;
//    System.out.println("n decremented to " + n + " in heap");
        h[0] = h[n];
        h[0].setHeapIndex(0);
        demote(0);
        removed.setHeapIndex(-1);

        return removed;
    }

    public void remove(Queueable x) {

        int i = x.getHeapIndex();


        n--;
//    System.out.println("n decremented to " + n + " in heap");
        h[i] = h[n];
        h[i].setHeapIndex(i);
        if (0 > this.h[i].compareTo(x)) {
            promote(i);
        } else {
            demote(i);
        }
        x.setHeapIndex(-1);

    }

    private void promote(int i) {
//    System.out.println("promoting " + i + ": " + h[i]);
        if (0 == i) {
            return;
        }
        int p = (i + 1) / 2 - 1;
        if (0 > this.h[i].compareTo(this.h[p])) {
            Queueable x = h[i];
            h[i] = h[p];
            h[p] = x;
            h[i].setHeapIndex(i);
            h[p].setHeapIndex(p);
            promote(p);
        }
    }

    private void demote(int i) {
        if ((i + 1) << 1 > n) {
            return;
        }
        int c = ((i + 1) << 1) - 1;
        if (c + 1 < n && 0 > this.h[c + 1].compareTo(this.h[c])) {
            c++;
        }

        if (0 > this.h[c].compareTo(this.h[i])) {
            Queueable x = h[i];
            h[i] = h[c];
            h[c] = x;
            h[i].setHeapIndex(i);
            h[c].setHeapIndex(c);
            demote(c);
        }
    }

}
