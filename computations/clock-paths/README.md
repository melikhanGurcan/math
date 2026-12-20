# Optimal supports after clock-path expansion

The [paper](../../preprints/clock-paths/) counts distinct supports of normalized optimal certificates after replacing selected constraints by paths. The [checker](check.py) uses exact rational arithmetic and no external data.

## Reproduce

Run both commands from this directory with Python 3.11 or later. Each comparison should produce no output. The checks stay active with optimization enabled.

~~~sh
python3 -IB check.py | diff -u expected.json -
python3 -IBO check.py | diff -u expected.json -
~~~

## Reading the output

- **profiles** counts the 23 rational witnesses in Section 3. The checker constructs all 26 original rows and six sides, checks the primal point and verifies the dual balances, score and normalization for each generated support. The construction uses the face description in the [earlier paper](../../preprints/shortest-box-proofs/). The [earlier enumeration](../optimal-box-supports/) provides an alternative check on that face.
- **base_supports** sums the 305 original supports across the 23 witnesses. Two witnesses can have equal counts and very different behavior under splitting.
- **row23** lists all counts realized at the witnesses for one to five equal-length paths. The checker allocates each positive multiplier equally over every nonempty subset of paths, one subset at a time. It records both labels per used path, removes row 23 and deduplicates within each witness. The totals sum over witnesses.
- **row6** tests unequal arms, equal arms, an added positive cycle and two diamonds in series. It compares unions of shortest paths with edge subsets covered by their own shortest paths, then verifies lifted flows and deduplicates supports.
- **five_vertices** groups all 1,024 graphs on five ordered vertices by the number of distinct nonempty path unions. The key zero counts 183 graphs with no route from 0 to 4. The remaining 841 have odd counts. Edge lengths equal the difference of vertex indices. Closure under path union agrees exactly with the incoming and outgoing edge test on all graphs.

The program also checks the spectrum arithmetic for each odd union count through 511. This last test treats the number as an input and makes no claim that every odd value arises from a network. The proof over the real parameter range for parallel paths is in [ClockLabels](../../lean/IntervalCertificates/ClockLabels.lean).

## Signed counts and intervals

The **weighted** section tests all 8,192 subsets of the 13 loop-free directed arcs allowed on five labelled vertices, with no incoming arc at vertex 0 or outgoing arc at vertex 4. There are 6,992 reachable instances. Three positive integer length assignments per graph give 24,576 cases. For each assignment the checker does the following.

1. Enumerate simple paths, select the shortest ones and close their edge sets under union.
2. Independently relax edge distances, cap them at the distance to the sink and enumerate all balanced subsets of tight edges.
3. Check equality of the two families after removal of the empty set. Verify that odd degree exceeds even degree by one exactly in reachable instances. Degree counts edges plus touched internal vertices. Its parity agrees with the rank used in the paper.
4. Restore the empty union. Check strict rank growth, unit rank increments on covers and cancellation in every strict interval. Families with identical labelled edge sets are examined once across all inputs.

Across 178 distinct families, including the family with no nonempty union, the program checks 18,727 intervals with distinct endpoints and 6,744 cover relations. An independent subset summation also verifies the signed local identity on each reachable graph before restricting to tight edges. The **boundary** tests include parallel labels and a zero-length loop. The latter demonstrates why allowing zero-cost repetitions can invalidate the assertion for shortest walks.

[ParityTheorem](../../lean/IntervalCertificates/ParityTheorem.lean) proves the weighted parity statement for all finite labelled edge sets satisfying the paper's terminal and positivity assumptions. [ParityGrading](../../lean/IntervalCertificates/ParityGrading.lean) proves the interval identity in Section 7. The additional calculations check 6,760 intervals of rank difference two and 2,891 integer inversions.
