# Gaps with isolated observation windows

[Research draft](../../preprints/isolated-windows/paper.pdf) · [Scope](../../preprints/isolated-windows/) · [Program](check.py) · [Reference output](expected.json)

## Reproduction

Run from this directory with Python 3.11 or later. The program uses only the standard library and checks the digest of the [companion calculation](../imperfect-peaks/check.py) before loading it. Keep both directories together. Each command prints the reference JSON.

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## Enumerating graphs

The program visits all 2,131,018 labelled simple graphs on two through seven vertices, including the empty graphs. For each size of edge subset it records the largest number of labels hit. On up to five vertices it enumerates the subsets directly. For six and seven vertices it combines results from every single-edge deletion and adds the full graph. Each byte of a bit mask records the attainable numbers of hit labels for a given edge count. Graphs with identical maxima are interchangeable in the subsequent calculations.

For each profile, choose the number of edges to use for pairs and the number of single hits to add within the drop budget. Keep every count that covers at least $B$ labels. At a fixed total number of sites, a dynamic program combines groups in every possible size split. It records the fewest groups for each union of counts and applies the total-site cutoff only to the output of that step. Later steps use the uncut unions because sites from another group can supply single hits. This enumeration does not use the matching formula.

## Results

Write $n$ for the number of ordinary labels, $N$ for the total per receiver, $M$ for the number of sites, $D$ and $F$ for the smaller drop and spurious budgets across receivers, $B=\max(0,N-F)$ and $t=\max(0,B-D)$.

| Test | Range | Comparisons |
|---|---|---:|
| Fixed-site existence of at least $r$ runs | $3\le t\le n\le7$, $0\le D\le n$, $1\le M\le17$, $2\le r\le4$ | 5,100 |
| Prescribed sets | Same resource grid, every nonempty subset of the central block from Theorem 2 | 5,644 |
| Minimum number of groups | Feasible targets with $t\ge4$ and $M\ge B$ | 2,822 |
| Crossed graphs | $3\le t\le16$, all allowable edge counts and matching sizes in the construction, $D$ in 0, 1, 5, 20 | 812 |
| Unrestricted-site constructions | $2\le n\le16$, zero to three late labels, $0\le D,F\le N+1$ | 10,570 |
| Unrestricted-site optima by interval selection | Same budget grid through five vertices | 824 |

The unrestricted optimum uses the latest left endpoint for each possible right endpoint and maximizes the number of intervals with a gap between successive choices. For the site-cap counterexample the two groups give the singleton 13 and the empty set, respectively.

## Eight windows at each receiver

The companion program compares a half-grid search with elimination of the continuous timing constraints. The two extra windows at the first receiver are centred at 1400 and 1900. The second receiver uses centres one unit earlier. The budget index is $d_0+2d_1+4f_0+8f_1$ with one bit per allowance. Only index 15 gives any counts, exactly 4 and 6. The witnesses store twice the wall parameter, twice the clock offset, then each site, twice its emission time and four window assignments. A null assignment marks a discarded path. These are synthetic inputs.
