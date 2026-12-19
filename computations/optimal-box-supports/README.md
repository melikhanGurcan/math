# All supports of optimal box certificates

The [companion paper](../../preprints/shortest-box-proofs/paper.pdf) classifies the optimal certificates of a shifted box. This exact calculation checks the count on representatives of all 80 attainable combinations of active pieces and vanishing penalties. The largest family contains 56 different supports. Each support records every positively weighted inequality, including any redundant opposite pair of bounds.

## How to reproduce

Use Python 3.11 or later in this directory. The [program](check.py) reads the matrix constants from the [delay profile](../full-delay-axis/profile.py) and uses only the standard library. Its checks remain active with optimization enabled.

~~~sh
python3 -IB check.py | diff -u expected.json -
python3 -IBO check.py | diff -u expected.json -
~~~

## What is counted

By [shiftedFace](../../lean/IntervalCertificates/ShiftFace.lean), the only possible model rows for positive displacement are 0, 6, 17, 18, 23 and 24. Six more labels occur in the output. A label starting with p denotes an upper bound and one starting with q denotes a lower bound. The index is the zero-based coordinate.

The checker determines minimal positive dependencies directly on these twelve normals. There are six columns, so a minimal dependence uses at most seven rows. Fixing the last coefficient to one gives a unique solution for the others precisely when the selected subsystem has a one-dimensional kernel with a vector nonzero at that last entry. Strict positivity then gives minimality. Every nonnegative cancellation decomposes into such dependencies by subtracting a positive multiple until an entry disappears.

At each sample the checker verifies a primal point against all 26 rows and six sides. An elementary dependence can appear in an optimal sum only if its weighted slack vanishes. Taking all unions of the remaining supports, with at least one term of positive radius mass, gives every optimal support. Such a union is attained by summing the weights and normalizing. This enumeration feeds neither the formula for the count nor the predicted supports into the search.

## Reading the output

In [expected.json](expected.json), pieces lists all maximizers among A, B and C. The four digits of free indicate zero values of the displacement slack, the widths on coordinates 0 and 2 and the width on coordinate 5, in that order. The by_total_size table counts distinct supports including all sides. The code checks the number of shortest supports and the two separately minimized sizes.

All seven nonempty active subsets are feasible for a positive width on coordinate 5. With width zero only A, B and AB are possible. The other three flags can be chosen independently in the displayed examples, giving eight times ten combinations. Taking one representative per combination checks the written classification. The formula throughout the real parameter range follows from the proof in the paper.
