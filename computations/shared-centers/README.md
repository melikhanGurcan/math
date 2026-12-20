# Shared centre placement

[Research draft](../../preprints/shared-centers/paper.pdf) · [Proof scope](../../preprints/shared-centers/) · [Program](check.py) · [Reference output](expected.json)

Run in this directory with Python 3.11 or later. No external packages or data are required. Both commands should print the reference JSON.

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## Quotas and incompatible optima

The sample contains every multiset of at most five indexed intervals with integer endpoints in $[0,2]$ and two possible receiver labels. Each interval describes the legal centres for one index. Repeated intervals carry separate charges. Test zero through three centres. A direct enumeration of centre subsets suffices because moving any useful centre to the least right endpoint among its hits preserves all of them. Extra unused slots may be filled without losing any hit.

A separate recursion drops an index of least right endpoint or uses that endpoint as a centre. For each instance both programs return the componentwise minimal drop pairs. The calculation tests every pair of quotas between zero and the respective record sizes. Infeasible quotas passing the individual and pooled tests are also checked against all nonnegative weighted objectives. In two dimensions this amounts to intersecting a chord between two frontier points with the rectangle below the quota pair. The program compares integer cross products.

| Quantity | Count |
|---|---:|
| Frontier comparisons | 24,752 |
| Incompatible individual optima | 2,090 |
| Integer quota pairs tested | 236,912 |
| Infeasible pairs passing individual and pooled tests | 1,432 |
| Among those, pairs passing every weighted test | 138 |

The smallest examples use two, three and four indices respectively for incompatible optima, misleading pooled tests and misleading weighted tests. Section 4 gives the minimality arguments without a grid restriction.

## Every loss between the endpoints

Use one through four receivers, one through four centres, and all nondecreasing lists of individual coverages from zero through six. Each row with at least as many hits as centres gets two extra isolated arrivals. All windows have full width one. At each step move just one arrival by one unit until stations in every column coincide. A prefix program computes the exact maximum hit count by considering whether a final arrival is skipped or covered by a window ending there.

The 1,316 profiles use 49,280 moves and realize 8,737 distinct pairs of profile and loss. The program checks the starting loss, individual coverage after every move, change of at most one in the pooled optimum, final loss zero and attainment of the full integer interval. Related profiles and moves share inputs. The checks establish agreement on this finite family.

## Zero-width exceptions

[Point check](point.py) · [Reference output](point.json)

Run `python3 -IB point.py` or `python3 -IBO point.py`. Both commands should match the second reference output. For two point receivers, sort time columns by the pair of nonnegative arrival multiplicities and omit zero columns. This enumerates the possible histograms up to time relabelling. The top $h$ column sums give the pooled optimum. For each pair of record sizes $0 \le n_1 \le n_2 \le 9$ and each $h$ from one to four, group by both individual optima. The 82,984 histograms give 2,938 profiles and 10,926 pairs of profile and loss. All 230 profiles missing an intermediate loss have $h=1$.

The transfer construction also runs on 252 three-receiver profiles with radii zero, zero and two. Use every nondecreasing triple of coverages from zero through six and two through four centres. Each row with at least $h$ hits gets two isolated extras. The minimum pitch of eight exceeds twice the largest radius. The 3,888 configurations include 512 checks by a second method that branches on a least right endpoint for records with at most five main hits in total. These are finite consistency checks and may revisit the same configurations.

## One centre with mixed widths and shared shifts

[Program](mixed.py) · [Reference output](mixed.json) · [Indexed real proof](../../lean/IntervalCertificates/SharedMixSpectrum.lean) · [Clock tests](../../lean/IntervalCertificates/SharedMixClock.lean)

Run both commands and compare each output to the reference file.

~~~sh
python3 -IB mixed.py
python3 -IBO mixed.py
~~~

**Freely chosen records.** A row is $(W,D,\varepsilon)$, with $W$ individual hits, $D$ drops and radius $\varepsilon$. Use the two empty forms $(0,0,0),(0,0,1)$ and the product of $W=1,\ldots,4$, $D=0,1$ and $\varepsilon=0,1,3$. Take all 3,276 triples in nondecreasing lexicographic order with repetition. For each integer sum in the one-centre test, retain a representative contribution vector and concentrate its positive-width total. Construct the indexed records and verify the individual maxima, pooled maximum and origin counts by inclusive interval depths. The 14,917 constructions include 7,587 with a divided positive-width row. In 106 triples an intermediate sum is unattainable. Necessity of the test follows from the proof, since the program only constructs predicted scores.

**Shared shift.** Use the six nonempty closed intervals with integer endpoints in $[0,2]$, including singleton intervals. Each family is a multiset of zero through three intervals. Use all ordered pairs of families and the six shift intervals with integer endpoints in $[-1,1]$. Check the returned centre and shift directly. Compare the sweep with enumeration of each integer shift, recomputing the peak over all lower endpoints. Integer inputs admit integer witnesses by the endpoint reduction in Section 7. The reference tests membership directly without using the sweep or its depth routine. The pair tests independently check joint coverage. All 42,336 cases agree. In 11,940 cases every index can be covered. In 4,332 cases the shift interval includes zero and permitting a shift improves on the nominal score.

All counts describe deterministic checks over related synthetic cases. The tests use exact integers, and do not measure running time on physical recordings.

## Affine clocks and a tight pair

[Scan and checker](triples.py) · [Reference output](triples.json) · [Triple theorem](../../lean/IntervalCertificates/SharedTriplePivot.lean) · [Scan lemmas](../../lean/IntervalCertificates/SharedTripleScan.lean)

~~~sh
python3 -IB triples.py > reproduced.json
cmp reproduced.json triples.json
python3 -IBO triples.py > reproduced.json
cmp reproduced.json triples.json
~~~

Pass a list of triples `(slope, lower intercept, upper intercept)` to `scan(rows, left, right)`. Use integers or standard Python fractions. Each row requires $a_i+s_i c\le z\le b_i+s_i c$ with one common clock $c$ and centre $z$. Both clock endpoints are included.

The first two return values are an earliest witness and an empty conflict, or `None` and up to three original zero-based indices. A reversed clock box fails even for an empty list. A reversed row needs one index. The remaining return values record the last pair that raised the clock, if any, and the number of raises. The scan groups equal slopes and keeps the original indices of both extrema. It computes the maximum of the left endpoint and all $(a_i-b_j)/(s_j-s_i)$ with $s_i<s_j$ after checking all pairs through prefix extrema. This takes $O(n)$ arithmetic operations after sorting $n$ rows. The supplied implementation stores the sorted list, using $O(n)$ space.

The reference enumerates the left endpoint and every crossing of a lower and an upper line with different slopes inside the box. At each event it tests the largest lower endpoint against all upper endpoints. Each negative answer is checked again on the reported rows and on each one-row deletion, always retaining the clock box. For a positive answer the checker verifies every row. The reference comparison also checks that the clock is earliest.

Take every multiset of zero to four rows from the product of the slopes $-1,0,1,2$ and the intervals $[-1,-1],[-1,1],[0,0],[1,1]$. Use three clock boxes $[-1,1],[0,0],[-1,0]$.

| Outcome | Queries |
|---|---:|
| Joint witness | 5,091 |
| Minimal pair conflict | 8,505 |
| Minimal triple conflict | 939 |
| Total | 14,535 |

For every final clock above the left endpoint, the program checks every pair attaining the maximum, including ties in 2,118 queries. It tests 3,734 exterior rows against the corresponding triple decisions. The 246 additional cases include rational data, unordered slopes, duplicates and reversed intervals. Six deliberately corrupted answers are rejected.

The sharp family in Section 10 attains $2g-3$ raises for all 32 tested sizes $g=2,\ldots,30,64,257,1024$. The largest case takes 2,045 raises. These tests check the count and the witness or conflict, without enumerating all events. The general count and its sharpness have written proofs. All data here are synthetic.
