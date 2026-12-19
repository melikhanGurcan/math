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

The program also checks the spectrum arithmetic for each odd union count through 511. This last test treats the number as an input and makes no claim that every odd value arises from a network. The proof over the real parameter range for parallel paths is in [ClockLabels](../../lean/IntervalCertificates/ClockLabels.lean). The network arguments in Sections 4–5 are written proofs.
