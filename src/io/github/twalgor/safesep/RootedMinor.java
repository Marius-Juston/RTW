package io.github.twalgor.safesep;

import io.github.twalgor.common.Graph;
import io.github.twalgor.common.XBitSet;

abstract class RootedMinor {
    final Graph g;
    final XBitSet root;

    RootedMinor(final Graph g, final XBitSet root) {
        this.g = g;
        this.root = root;
    }

}
