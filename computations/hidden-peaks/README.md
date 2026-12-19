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
