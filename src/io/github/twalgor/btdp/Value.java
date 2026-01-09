package io.github.twalgor.btdp;

public class Value implements Comparable<Value> {
    private static final Value INFEASIBLE = new Value(Integer.MAX_VALUE, 0);
    public int width;
    private int rigidity;

    public Value(int width, int rigidity) {
        this.width = width;
        this.rigidity = rigidity;
    }

    public void add(Value v) {
        if (v.width > width) {
            width = v.width;
            rigidity = v.rigidity;
        } else if (v.width == width) {
            rigidity += v.rigidity;
        }
    }

    @Override
    public int compareTo(Value v) {
        if (width != v.width) {
            return width - v.width;
        }
        return rigidity - v.rigidity;
    }

    @Override
    public String toString() {
        if (this == INFEASIBLE) {
            return "INFEASIBLE";
        }
        return "(" + width + "," + rigidity + ")";
    }

    @Override
    public boolean equals(Object x) {
        Value val = (Value) x;
        return width == val.width && rigidity == val.rigidity;
    }
}

