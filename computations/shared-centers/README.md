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
