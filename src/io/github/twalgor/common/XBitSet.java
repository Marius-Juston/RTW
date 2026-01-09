/*
 * Copyright (c) 2016, 2019, 2022 Hisao Tamaki
 */
package io.github.twalgor.common;

import java.io.Serializable;
import java.util.BitSet;
import java.util.Comparator;
import java.util.HashSet;
import java.util.Set;

/**
 * This class extends {@code java.util.BitSet} which implements
 * a variable length bit vector.
 * The main purpose is to provide methods that create
 * a new vector as a result of a set operation such as
 * union and intersection, rather than modifying the
 * existing one.  See API documentation for {@code java.util.BitSet}.
 * <p>
 * November 2019: some methods are moved from Util class
 * <p>
 * ?? 2021: static method all added
 *
 * @author Hisao Tamaki
 */

public class XBitSet extends BitSet
        implements Comparable<XBitSet> {

    /**
     * holds the reference to an instance of the {@code CardinalityComparator}
     * for {@code BitSet}
     */
    public static final Comparator<BitSet> cardinalityComparator =
            new CardinalityComparator();
    /**
     * holds the reference to an instance of the {@code DescendingComparator}
     * for {@code BitSet}
     */
    private static final Comparator<BitSet> descendingComparator =
            new DescendingComparator();

    /**
     * Creates an empty {@code XBitSet}.
     */
    public XBitSet() {
    }

    /**
     * Creates an empty {@code XBitSet} whose initial size is large enough to explicitly
     * contain members smaller than {@code n}.
     *
     * @param n the initial size of the {@code XBitSet}
     * @throws NegativeArraySizeException if the specified initial size
     *                                    is negative
     */
    public XBitSet(final int n) {
        super(n);
    }

    /**
     * Creates an {@code XBitSet} with members provided by an array
     *
     * @param a an array of members to be in the {@code XBitSet}
     */
    public XBitSet(final int[] a) {
        for (final int j : a) {
            set(j);
        }
    }

    /**
     * creates an {@code XBitSet} with all the first {@code n} bits set
     *
     * @param n
     * @return an {@code XBitSet} with all of the first {@code n} bits set
     */
    public static XBitSet all(final int n) {
        final XBitSet result = new XBitSet(n);
        for (int i = 0; i < n; i++) {
            result.set(i);
        }
        return result;
    }


    public static XBitSet largest(final Iterable<? extends XBitSet> col) {
        XBitSet largest = null;
        for (final XBitSet x : col) {
            if (largest == null ||
                    cardinalityComparator.compare(x, largest) > 0) {
                largest = x;
            }
        }
        return largest;
    }


    public static Set<XBitSet> convertAll(final Iterable<? extends XBitSet> sets, final int[] map) {
        final Set<XBitSet> converted = new HashSet<>();
        for (final XBitSet vs : sets) {
            converted.add(vs.convert(map));
        }
        return converted;
    }

    /**
     * Returns {@code true} if this target {@code XBitSet} is a subset
     * of the argument {@code XBitSet}
     *
     * @param set an {@code XBitSet}
     * @return boolean indicating whether this {@code XBitSet} is a subset
     * of the argument {@code XBitSet}
     */
    public boolean isSubset(final XBitSet set) {
        final BitSet tmp = (BitSet) clone();
        tmp.andNot(set);
        return tmp.isEmpty();
    }

    /**
     * Returns {@code true} if this target {@code XBitSet} has a
     * non-empty intersection with the argument {@code XBitSet}
     *
     * @param set an {@code XBitSet}
     * @return boolean indicating whether this {@code XBitSet}
     * intersects with the argument {@code XBitSet}
     */

    public boolean intersects(final XBitSet set) {
        return super.intersects(set);
    }


    /**
     * Returns a {@code XBitSet} that is the union of this
     * target {@code XBitSet} and the argument {@code XBitSet}
     *
     * @param set an {@code XBitSet}
     * @return the union {@code XBitSet}
     */
    public XBitSet unionWith(final XBitSet set) {
        final XBitSet result = (XBitSet) clone();
        result.or(set);
        return result;
    }

    /**
     * Returns a {@code XBitSet} that is this
     * target {@code XBitSet} with specified bit set
     *
     * @param i the bit to be set
     * @return the resulting {@code XBitSet}
     */
    public XBitSet addBit(final int i) {
        final XBitSet result = (XBitSet) clone();
        result.set(i);
        return result;
    }

    /**
     * Returns a {@code XBitSet} that is this
     * target {@code XBitSet} with specified bit cleared
     *
     * @param i the bit to be cleared
     * @return the resulting {@code XBitSet}
     */
    public XBitSet removeBit(final int i) {
        final XBitSet result = (XBitSet) clone();
        result.clear(i);
        return result;
    }

    /**
     * Returns an {@code XBitSet} that is the intersection of this
     * target {@code XBitSet} and the argument {@code XBitSet}
     *
     * @param set an {@code XBitSet}
     * @return the intersection {@code XBitSet}
     */
    public XBitSet intersectWith(final XBitSet set) {
        final XBitSet result = (XBitSet) clone();
        result.and(set);
        return result;
    }

    /**
     * Returns an {@code XBitSet} that is the result of
     * of removing the members of the argument {@code XBitSet}
     * from the target {@code XBitSet}.
     *
     * @param set an {@code XBitSet}
     * @return the difference {@code XBitSet}
     */
    public XBitSet subtract(final XBitSet set) {
        final XBitSet result = (XBitSet) clone();
        result.andNot(set);
        return result;
    }


    @Override
    /**
     * Compare the target {@code XBitSet} with the argument
     * {@code XBitSet}, where the bit vectors are viewed as
     * binary representation of an integer, the bit {@code i}
     * set meaning that the number contains {@code 2^i}.
     * @return negative value if the target is smaller, positive if it is
     * larger, and zero if it equals the argument
     */
    public int compareTo(final XBitSet set) {
        final int l1 = length();
        final int l2 = set.length();
        if (l1 != l2) {
            return l1 - l2;
        }
        for (int i = l1 - 1; i >= 0; i--) {
            if (get(i) && !set.get(i)) return 1;
            else if (!get(i) && set.get(i)) return -1;
        }
        return 0;
    }

    /**
     * Converts the target {@code XBitSet} into an {@code XBitSet}
     * according to the conversion map: a bit {@code b} is in the result
     * if and only if {@code b} = {@code conv[a]} for some bit {@code a}
     * in the target. Those {@code a} such that {@code conv[a] < 0} are ignored.
     *
     * @param conv the conversion map of type {@code int[]}
     * @return the converted {@code XBitSet}
     * @throws IndexOutOfBoundsException when {@code conv[a]} is negative for some
     *                                   bit {@code a} set in the target.
     *                                   Nov 18, 2019 added by Hisao Tamaki.
     */
    public XBitSet convert(final int[] conv) {
        final XBitSet result = new XBitSet();
        for (int v = nextSetBit(0); v >= 0; v = nextSetBit(v + 1)) {
            if (conv[v] >= 0) {
                result.set(conv[v]);
            }
        }
        return result;
    }

    /**
     * Converts the target {@code XBitSet} into an array
     * that contains all the members in the set
     *
     * @return the array representation of the set
     */
    public int[] toArray() {
        final int[] result = new int[cardinality()];
        int k = 0;
        for (int i = nextSetBit(0); i >= 0; i = nextSetBit(i + 1)) {
            result[k++] = i;
        }
        return result;
    }


    /**
     * String representation of the target {@code XBitSet}.
     *
     * @return the string representation of the target
     */
    @Override
    public String toString() {
        return cardinality() + super.toString();
    }

    @Override
    public boolean equals(Object o) {
        return o instanceof XBitSet && compareTo((XBitSet) o) == 0;
    }

    /**
     * A comparator for {@code BitSet}. The {@code compare}
     * method compares the two vectors the binary integer values
     * where the highest bit is the most significant.
     */
    static class DescendingComparator implements Comparator<BitSet>, Serializable {
        @Override
        public int compare(final BitSet s1, final BitSet s2) {
            final int l1 = s1.length();
            final int l2 = s2.length();
            if (l1 != l2) {
                return l1 - l2;
            }
            for (int i = l1 - 1; i >= 0; i--) {
                if (s1.get(i) && !s2.get(i)) return 1;
                else if (!s1.get(i) && s2.get(i)) return -1;
            }
            return 0;
        }
    }

    /**
     * A comparator for {@code BitSet}. The {@code compare} method compares
     * the two sets in terms of the cardinality. In case of
     * a tie, the two sets are compared by the {@code DescendingComparator}
     */
    static class CardinalityComparator implements Comparator<BitSet>, Serializable {
        @Override
        public int compare(final BitSet s1, final BitSet s2) {
            final int c1 = s1.cardinality();
            final int c2 = s2.cardinality();
            if (c1 != c2) {
                return c1 - c2;
            } else
                return descendingComparator.compare(s1, s2);
        }
    }

}
