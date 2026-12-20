# Computing the fewest delay groups

[Research draft](../../preprints/group-counts/paper.pdf) · [Scope](../../preprints/group-counts/) · [Program](check.py) · [Reference output](expected.json)

Run from this directory with Python 3.11 or later and its standard library. Both commands print the same reference JSON.

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## A separate finite calculation

1. Generate simple graphs on $2\le n\le7$ labels in nonincreasing degree order. Every graph has such a labelling. Ties can give repeated isomorphic graphs. The rows of `enumeration` list the order, number of generated graphs, and number of distinct coverage profiles.
2. For each exact union of vertices, record the fewest selected edges giving that union. Any selection extends up to the full graph without losing coverage. This yields the largest coverage $z_s$ obtainable with exactly $s$ edges. Neither a matching formula nor a group-count prediction enters this calculation.
3. Work with counts relative to the drop allowance $D$. Selecting $s$ paired sites and $D-h$ single hits gives relative count $s-h$. This works before clipping when $0\le h\le D$ and $z_s\ge t+h$, since $B=t+D$ labels must be occupied. The relative sets stabilize for $D\ge n-t$.
4. Store a bit for each relative count from $\lceil t/2\rceil$ to $t-1$. A lower bit flags any count below the block. Such a count survives whenever the site cap can admit a target at all. A higher bit flags a count at or above $t$. Any group admitting a count above $t$ also admits $t$, since it has at least $t$ incident labels and at least $t$ edges. At most $t$ edges suffice to reach $t$ labels, and one can extend that selection to exactly $t$ edges.
5. Minimize the group count for every union of bits and every site total from 1 to 100 by trying each last group. Apply the cap $M-D$ to the relative counts only when reading the result. Keeping the full union during the recursion allows the other groups to supply single hits.
6. Compare with the theorem for every nonempty central target. In a separate test, grow the three extremal graph constructions edge by edge. Check the matching number after each addition by recursively omitting or pairing the first available vertex.

## Results

The main grid uses $2\le t\le n\le7$, $0\le D\le64$ and $1\le M\le100$. The three entries of each feasible-case array refer to $M\ge B$, $b_r<M<B$ and $M=b_r$, respectively.

| Check | Cases |
|---|---:|
| All target and parameter combinations | 344,500 |
| Insufficient sites | 118,582 |
| Feasible | 225,918 |
| Feasible with $t=2$ or $3$ | 48,295 |
| Feasible on the previous grid with $t\ge4$, $D\le40$, $M\le55$ | 55,205 |
| Maximum edge counts checked directly | 34 |
| Intermediate graphs checked through twelve labels | 4,852 |

The smaller grids are subsets of the main grid. These are finite checks of the graph model. No measurements from a physical environment were used.

## Checking the jump at the arrival level

For every $n$ from 2 to 64, take $N=n$, $F=0$ and $D=n-2$. In the first schedule one star uses $n-1$ sites. In the second, $n$ groups each contain one site with the same pair of labels. For each choice of active group the program retains its pair and adds $n-2$ sites making single hits. It tests both receivers with alternating window shifts of magnitude $3/4$ in exact integer arithmetic. All 2,142 assignments cover every window within budget. These are constructive checks. The impossibility of using fewer than $n$ groups at $n$ sites is proved in [GroupJump](../../lean/IntervalCertificates/GroupJump.lean).

## Checking the second proof

[Direct proof calculation](direct.py) · [Reference output](direct.json)

From this directory, run both commands. They require the same Python environment as the main calculation. The program checks the digest of the adjacent graph generator before loading it. No other part of the main calculation is run.

~~~sh
python3 -IB direct.py
python3 -IBO direct.py
~~~

This calculation follows Sections 7–9 of the paper. It minimizes the sum of degrees of matched vertices among all maximum matchings. To do this, it branches on the first remaining vertex and chooses whether to omit it or to pair it with each available neighbour. It reuses the result for each subset of remaining vertices. The proof is then tested using the selected matching.

The first panel contains 17,800 graphs in nonincreasing degree order on two to seven vertices. Every isomorphism class is represented and some have several labellings. The second panel adds 77 constructions, including the two extremal families and examples with a disjoint triangle. It reaches fifteen vertices. The totals count tested inputs including repetitions.

| Intermediate check | Number |
|---|---:|
| Inputs with at most one exposed incident vertex | 17,569 |
| At least two exposed and no strong contact | 52 |
| One strong contact | 183 |
| Several strong contacts | 73 |
| Single-edge switches satisfying (5) | 61,862 |
| Choices of two partners in the case with no strong contact | 120 |
| Pairs of exposed neighbours at strong contacts | 2,036 |
| Equality in (7) | 88 |
| Equality in (4) among the 308 inputs with at least two exposed vertices | 54 |

The program also checks the exact polynomial identities following (7). Four inputs with several strong contacts use the first inequality and 69 use the second.

A negative control uses two disjoint paths of orders five and three. A maximum matching of size three and degree sum ten violates the degree test. Switching one edge lowers the sum to nine, the optimum. This checks the need for care when selecting a matching for this proof.
