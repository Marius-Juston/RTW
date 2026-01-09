package io.github.twalgor.heap;

public interface Queueable extends Comparable {
    int getHeapIndex();

    void setHeapIndex(int i);
}
