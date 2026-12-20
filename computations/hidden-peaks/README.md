# Counting with hidden peaks

[Research draft](../../preprints/hidden-peaks/paper.pdf) · [Proof scope](../../preprints/hidden-peaks/) · [Program](check.py) · [Reference output](expected.json)

## Reproduction

Use Python 3.11 or later in this directory. The program uses only the standard library. The following checks use normal and optimized Python. Each produces the same JSON as the reference.

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## Locations in a catalogue

Every one of the 64 simple graphs on labels 0 through 3 is tested against all pairs of displayed subsets, both budgets from 0 through 2 and two choices of the allowed hidden labels. The first allows all labels on both sides. The second excludes label 3 on the left and label 0 on the right. These choices concern eligibility for suppression. Displaying an excluded label is still allowed.

The direct calculation enumerates every site subset and tests its exact occupied labels at each receiver. A different calculation removes mandatory charges, solves the visible matching problem by deleting one vertex at a time, and maximizes induced edge count over viable supersets. The 294,912 comparisons include 56,420 nonempty intervals. Of these, 23,538 contain several counts. An extra six-label example uses two groups.

## Freely located hidden windows

Enumerate every sorted list of length 0 through 7 on the seven integer times 0 through 6, allowing repetitions. Window widths are 0, 1, 2 and 4. For each record test every window budget from zero to the number of entries. A path index remains a separate bit when several times coincide.

| Comparison | Method |
|---|---|
| Optimal placement | Enumerate unions of left-anchored intervals. Any nonempty covering interval can move its left endpoint to the first point it covers without losing hits. |
| Dynamic program | Compare dropping the last entry and covering it by a right-anchored interval. |
| Lower certificate | Enumerate all indexed subsets and their maximum occupancy in a single interval. Compare the resulting maximum in (5) with the placement optimum. |
| Integer prices | Check the prefix increments and their packing capacity for every price from zero to the list length. Independently search by adjacent price comparisons. |

Across 13,728 list and width combinations, the program compares 97,812 window budgets and examines 1,190,908 indexed subsets. These tests use exact integer comparisons. The values are counts of cases, with related cases sharing the same synthetic inputs.

The final example checks a direct hit and one off-catalogue echo at each receiver with shared wall 60, clock zero, site 22 and emission 42. One possible site and a mandatory display leave one as the only candidate count. The indexed model rejects it, while freely placed hidden windows admit it. No physical measurements enter these tests.

## Certificate sizes and shortest rejections

The [second program](loads.py) uses ordered incidence patterns. It has its own [reference output](loads.json) and uses the same Python environment.

~~~sh
python3 -IB loads.py
python3 -IBO loads.py
~~~

Sort $m$ residual path times. With zero-based indices, an interval starting at time $t_i$ reaches a block ending just before $r_i$. These endpoints are nondecreasing and $i<r_i\le m$. The program includes every sequence with these properties for $0\le m\le8$. If several entries coincide, using the first index of a tie covers all of its copies. Later anchored blocks that omit earlier ties are redundant. The calculation depends only on the block data, so no claim about physical realization of every sequence is needed.

One enumeration tries every subfamily of the anchored intervals and minimizes the uncovered path count for each window budget. A second enumeration records the size and maximum load of every subset of path indices. For each integer price from zero through $m$, the program also computes suffix costs and marks a path when adding it raises the optimum. It compares the resulting subset with the largest possible size at that load limit.

| Test | Cases |
|---|---:|
| Ordered patterns including the empty record | 2,056 |
| Subsets in each enumeration | 431,059 |
| Window budgets from 0 through $m+1$ across patterns | 19,633 |
| Cases with multiple tight subset sizes | 5,091 |
| Infeasible drop budgets from 0 through $D_h-1$ | 29,623 |
| Cases where rejection takes fewer indices than the smallest tight set | 22,124 |

The tests check the full set of tight sizes, the shared witness for consecutive window budgets and every comparison used by the first price search. For a rejected budget, the program independently enumerates the minimum certificate size. It then finds the first price with a strict violation, trims the corresponding packing and checks the exact load and size. The nine-index illustration is an extra example outside the grid.

These are exact checks of the program on the stated inputs. The [research draft](../../preprints/hidden-peaks/) links to general Lean proofs for real times.
