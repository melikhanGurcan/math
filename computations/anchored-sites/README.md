# Site additions in a fixed layout

Run `python3 -IB check.py` from this directory. The result must equal [expected.json](expected.json) in both ordinary and optimized mode. No packages are required.

For each order $n=2,3,4$, let the required number of ordinary labels range from two to $n$ and the drop budget from zero to three. Edges are bits indexed by the lexicographic list of unordered pairs. The number of ordinary labels and the effective window quota can differ. Set the number of windows to the larger of the two quantities and allow the difference as the spurious budget.

1. Explicitly choose the sites producing a pair in one group. Count their incident labels, then try every legal number of single hits from other unused sites. Compare all resulting counts with the matching formula, for 8,052 graph and total combinations including budget choices.
2. For two slots, compare global enumeration with the sum of the largest safe local sizes at the final total. Through three labels every nested choice of initial and allowed edges is included. At four labels test all ordered pairs of initial graphs with both masks full and with the second slot frozen. Include the empty target and one total beyond the combined mask size.
3. In a separate test keep the first graph frozen and add sites to two unrestricted empty slots. Here require a nonempty initial target below the effective window quota, as in Theorem 1. Test every addition up to one beyond physical capacity.

These finite tests compare 6,961,248 and 946,884 global plans respectively. They cover 658,560 and 3,083 decisions, including repeated outcomes. They do not estimate probabilities. See the [paper](../../preprints/anchored-sites/) for the proofs and the distinction between a fixed cap and the sum of the local maxima.
