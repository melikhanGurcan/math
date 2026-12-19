# Compatible source counts with a shared wall and clock

The two receivers can report six occupied windows apiece even when **three or five sources are possible and four are impossible**. This calculation checks an idealized model with one pulse per selected site. It also tests a family of exact counterexamples to replacing a discrete count set by its endpoints.

[Research draft](../../preprints/acoustic-catalogues/paper.pdf) · [Model and evidence](../../preprints/acoustic-catalogues/) · [Program](check.py) · [Expected output](expected.json)

## Reproduce the tables

Run from this folder with Python 3.11 or later. Only the standard library is used. Compare the JSON output with the reference file. The repository verifier does this automatically.

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## Model

All test instances have integer input, propagation speed one and receivers at zero and one. A site at $x>1$ emits at an independently chosen real time $e$. A wall at $W/2$ and clock offset $c$ are common to all pulses. At receiver $y$ the times are $e+x-y+cy$ and $e+W-x-y+cy$. Every arrival must fall in a recorded window and every window must be occupied. The windows have radius one in all three panels. A collision has no multiplicity information. The count is the number of selected distinct sites. An empty set of counts means that the catalogue and observations are incompatible.

## Two complete calculations

1. **Half-grid search.** Internally the sweep doubles time coordinates. For a direct window at receiver zero intersect it with a candidate direct window at receiver one shifted back by the relative delay. Do the same for the echo. If the resulting intervals are $[l,u]$ and $[L,U]$, the admissible delay lies in $[L-u,U-l]$. Record the four labels as a bit mask at every eligible grid point. Each site's list of options, including the possibility of no usable mask, is retained. Each distinct signature is processed once.
2. **Continuous elimination.** A separate search enumerates each site's absence or four ordered labels. It subtracts the travel constants and compares every pair of the four resulting emission intervals. Their intersection gives simultaneous bounds on $W$, $c$, $W+c$ and $c-W$. For each branch the program eliminates $c$ by comparing lower and upper affine functions of $W$. Doubled endpoints are exact because the slopes lie in $\{-1,0,1\}$. Infeasible prefixes are discarded. No sampling or numerical solver is used.

The first method preserves every feasible joint assignment by Theorem 3. It need not reproduce every continuous signature. The [finer grid calculation](../signature-cells/) studies that stronger requirement. The second method is independent of the half-grid search and its coverage algorithm. Both use the same forward model and inputs.

## What is checked

At each signature the minimum cover is obtained by a dynamic program over the covered labels. Keeping a shortest path to the same covered set is sufficient since only unprocessed sites are available thereafter. Any unused admissible site can be added, giving every count from that minimum through the number of admissible sites. Enumerating the Cartesian product of all choices and omissions checks the entire interval independently.

The search records a witness for every attainable count. In the JSON, each pair in `sites_and_twice_emissions` contains the original position and **twice** the emission time. The wall coordinate is `twice_W` divided by four. All four arrivals are checked directly. The count comes from the number of sites in a cover.

The program keeps first occurrences in increasing clock order, then increasing wall order. The outer bound for a pending signature is empty if any required label has no possible hit. Otherwise it uses the minimum number of sites able to supply two hits per receiver per site, through the number of usable sites. The inner bound collects all counts already proved. Entries in `changes` are triples of the processed count, inner set and outer set. All prefixes, including the initial one, are checked against the continuous answer. The first equality of both sets is recorded retrospectively. No work is omitted from this validation.

## Four worked examples

- The nominal six-window instance has eight sites. Forcing all sources to share a wall gives exactly 3 and 5. Separate walls admit all counts from 3 through 8.
- Moving both lists of centres by $(1,-1,-1,1,-1,1)$ admits 4 as well. This perturbation is at the boundary of the stability theorem.
- Moving only receiver one's list by $(3,3,-3,-3,3,3)$ gives no common solution. Independent per-site clocks give 3. The two relaxations are checked both by projection and by pooling options at common grid coordinates.
- In the eight-window instance the only feasible parameters are $W=101/2$ and $c=1/2$. Restricting both to integers loses all solutions.

## Deterministic panels

| Input family | Cases | Distinct signatures summed by case | Prefix checks | Early closures |
|---|---:|---:|---:|---:|
| Every subset of $J_n$ for $2\le n\le10$ | 92 | 270 | 362 | 9 |
| All common sign shifts at radius one for six windows | 64 | 470 | 534 | 11 |
| All gaps three or five in two four-window lists | 64 | 4,352 | 4,416 | 64 |
| Total | 220 | 5,092 | 5,312 | 84 |

The first family uses marks $2^i-1$ and $J_n=\{\lceil n/2\rceil,\ldots,n-1\}$. The second uses all 64 common sign patterns on the special six-window example. Three fill the missing count and 61 preserve it. In the third, the first centres are 30 and 29, sites are 2 through 6, and $15\le W\le20$. The three gaps at each receiver vary independently. All three panels use $-2\le c\le2$.

The sum of first closure indices is 2,112. It excludes signature generation and the cost of pending bounds. The continuous search reaches 91,040 feasible site and label assignments before testing complete coverage, including the choice of no site. The four worked examples are shown separately and are not added to these totals. These synthetic comparisons measure no speed advantage or detection performance on real signals.
