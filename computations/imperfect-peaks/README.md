# Counting sites with two kinds of observation error

A missing path and a spurious window affect opposite sides of the occupancy test. The former removes one predicted arrival before matching. The latter allows one observed window to remain unoccupied. The program tests each pair of allowances independently at each of two receivers. The data are synthetic.

[Research draft](../../preprints/imperfect-peaks/paper.pdf) · [Scope](../../preprints/imperfect-peaks/) · [Program](check.py) · [Reference output](expected.json)

## Reproduction

From this directory run the following with Python 3.11 or later and the standard library. Compare each output with the reference JSON or use the [collection verifier](../verify.py).

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## Interpret the output

A budget index is $d_0+2d_1+4f_0+8f_1$. Each bit permits one corresponding error. Bits zero and one refer to dropped paths at receivers zero and one. Bits two and three refer to spurious windows in the same order. Indices 0, 3, 12 and 15 mean exact observations, drops alone, spurious windows alone and both allowances at both receivers.

The five worked records share the six-window inputs of [the original calculation](../acoustic-catalogues/). The late record appends centres 1400 and 1399. The deletion removes label zero from both records. The split and offset changes at receiver one are $(3,3,-3,-3,3,3)$ and $(5,5,5,5,5,5)$.

| Record | Exact | Drops | Spurious | Both |
|---|---|---|---|---|
| Nominal | 3, 5 | 3–6 | 3–5 | 3–6 |
| Late | empty | 4, 6 | 3, 5 | 3–6 |
| Deletion | empty | 3 | 2 | 2, 3 |
| Split | empty | empty | empty | 4 |
| Offset | empty | empty | empty | empty |

Witnesses in the worked records store twice the value of $W$, twice the clock offset and the chosen pulses. Each pulse gives the site, twice its emission time and the four assigned window indices. The order is direct and reflected at receiver zero, then direct and reflected at receiver one. Indices start at zero in the concatenated left and right lists. A null entry denotes a dropped path. The wall position is $W/2$.

## Checks

- **Half-grid sweep.** Pair the possible retained copies of each direct arrival and echo. Intersect their timing intervals and retain all masks at every feasible half step. A signature is the full list of options by site. Identical signatures are processed once, in increasing clock then wall order.
- **Branch enclosure.** Freeze every site spending a drop. Since each receiver permits at most one, this requires at most two sites. Merge branches with equal drop expenditure, fixed count, fixed union and multiset of remaining mask lists. Check the shortest-cover interval against the entire product of choices and omissions. Recover actual pulse times for each accepted count.
- **Continuous comparison.** Separately enumerate omitted sites and explicit ordered label assignments with drops. Eliminate each emission time by intersecting all retained intervals. Project the combined bounds on $W,c,W+c,c-W$ to $W$. Verify all sixteen count sets and every intermediate enclosure against this result. The assignment count covers all budgets together before filtering for occupancy.
- **Constraint relaxations.** For a separate wall or clock per site, project each site's feasible region onto the remaining common axis before intersection. For separate emission times per receiver, remove comparisons across receivers. Added counts in the JSON are decisions admitted by the relaxation and excluded by the common model.
- **Graph calculation.** For every simple labelled graph on two to five vertices, including isolated labels, enumerate all edge subsets by cardinality. Check maximum coverage against the matching formula. For each graph separately allow zero to two additional labels, zero through $n$ drops, and zero through the total number of labels as spurious windows. Enumerate how many unused sites can each supply one extra label. This tests the reduced graph calculation independently of timings.

## Enumeration totals

| Input panel | Records | Budget cases | Prefix checks | Early closures |
|---|---:|---:|---:|---:|
| Worked examples | 5 | 80 | 650 | 8 |
| First group any four-label graph, second group a fixed matching | 64 | 1,024 | 20,488 | 819 |
| Interior shifts | 12 | 192 | 6,260 | 74 |
| Boundary shifts | 64 | 1,024 | 35,293 | 444 |
| Total | 145 | 2,320 | 62,691 | 1,345 |

The interior shifts rotate six positive and six negative half-unit shifts over the twelve centres, scaling all units by two for integral inputs. The boundary panel applies every common six-sign unit shift to both receivers. Across the four panels there are 4,616 signatures and 50,466 branch classes summed by input. The independent search visits 368,354 continuous assignments.

For each budget, branches whose outer bound is empty are removed before the prefix sequence. There are 60,371 remaining branch appearances, including repeats across budgets. The prefix count includes one initial check per budget case. The first closure indices sum to 25,051. In 49 cases the entire pending list was already empty. Early closure requires at least one branch still pending. The program continues to the end in every case. The indices exclude preprocessing costs and are not timing measurements.

## Scope of the formal result

[Schedule.exactCounts](../../lean/IntervalCertificates/BudgetPhysical.lean) derives the count formula for separated schedules with arbitrary nonnegative receiver budgets. [The graph construction](../../lean/IntervalCertificates/BudgetInstall.lean) supplies schedules for prescribed group statistics. The [resource calculations](../isolated-windows/) test the resulting bounds. The finite panels above also explore altered assumptions and timing inputs outside the separated theorem.
