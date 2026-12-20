# Two changes of lookup time

[Paper, Sections 10–11](../../preprints/timing-blocks/paper.pdf) · [Plan](double-plan.md) · [Formal results](../../lean/IntervalCertificates/PairedDouble.lean) · [Short calculation](double.json) · [Full calculation](double-full.json) · [Source and attribution](README.md)

## Question and conventions

A retained second has one of the labels O, S and X at each annotation
offset. A fixed paired score takes values −1, 0 or 1. We minimize the
mean score in O minus that in S. X contributes to length and neither
mean. No labels are exchanged. Choose an offset for each of the ranges
$[0,t)$, $[t,u)$ and $[u,N)$ of retained positions with $u-t\ge M$.
The outer pieces may be empty and offsets may repeat. The total
variation $|x-y|+|y-z|$ must be at most the budget. All tested $M$
satisfy $2M\le N$, so the single-change model is nested in the
two-change model. One can assign the middle piece to the longer
side and make one end piece empty.

We keep the ES2011a recording separate from six earlier meetings.
Each contributes two lag quotas. These are dependent summaries of
previously known data from the AMI Meeting Corpus, credited to the AMI
Consortium under CC BY 4.0. No new recordings were obtained for this
calculation. The results concern sensitivity to relabeling. They do not
estimate physical source counts, timing errors in the corpus or
performance in rescue conditions.

## Reproduction

Use Python 3.11 or later here. Only the last command requires NumPy.
No waveform, transcript or network connection is needed.

~~~sh
python3 -IB double.py --synthetic
python3 -IB double.py > short-repeat.json
cmp short-repeat.json double.json
python3 -IB double.py --full > full-repeat.json
cmp full-repeat.json double-full.json
python3 -IB double-direct.py
~~~

The quick run includes all fourteen series at zero and its right limit.
The full run evaluates all seven settings and checks 164 small inputs
against direct cut enumeration. Both runs check 1,600 ordered triples
of cells against endpoint enumeration. These checks include touching
cells, repeated cells, terminal singletons and cases where means can
be undefined. The single-change values on the continuous interval
are compared with [the prior profile](bounded.json). A difference
of tied witnesses between the two studies is possible because the
previous single-change study preferred the least gap before the cut.

## Reading a witness

Each series has a continuous calculation and, in the full table, a
separate grid calculation. The continuous cells are ordered by their
left endpoints in [cells.json](cells.json), starting at −500 and
ending with the singleton 500. The eleven grid points are −500,
−400, …, 500. These equally spaced points differ from the historical
uneven alignment grid.

Each profile consists of a budget tag, a single-change result, its
undefined flag and the three two-change results in order of dwell
bounds 1, 60 and 300 retained seconds. Budget tags are twice the
budget in milliseconds. Odd tags denote the right limit of the
preceding even tag. Thus 160 means exactly 80 ms and 161 denotes
the right limit at 80 ms.

* A single-change result gives the rational contrast, prefix length
  and two zero-based offset indices.
* Each two-change result is a pair of the winning record and an
  undefined flag. The record gives the rational contrast, $t$, $u$,
  three zero-based indices, and three offset witnesses in **quarter
  milliseconds**. At ties we minimize $t$, maximize $u$, then
  minimize the ordered indices lexicographically.
* A true flag reports at least one admissible assignment with an
  empty O or S class. A null result means no defined assignment was
  found. All tested recorded series had both means defined throughout.

For example, in IS1004a at ten lags, cuts 36 and 243 place 207
seconds in the middle. The offsets 430, 429.75 and 500 ms cost
$0.25+70.25=70.5$ ms. They attain $146/555$ at an 80 ms budget.
The single-change minimum there is $2713/10286$, strictly larger.
It reaches $146/555$ only above 80 ms.

## Thresholds and exact arithmetic

For three continuous cells $I,J,K$ let the gap be the distance
between closed hulls. The cost infimum is the larger of $d(I,K)$
and $d(I,J)+d(J,K)$. For a single offset cell repeated three times
zero cost is attained. In all other cases on the partition the
budget must exceed the infimum strictly. For the separate point
grid equality is allowed. The closed and half-open statements,
including overlapping intervals, are in the Lean file.

All endpoints in these calculations are integers, hence every
threshold is integral. A right limit can therefore be tested half
a millisecond above its threshold. For each half-open cell, keep
the left endpoint and a point one quarter millisecond below its right
endpoint. For the terminal singleton keep the point itself. Closed
cells in this partition have disjoint interiors. With a fixed middle
point, projecting to the outer cells minimizes the cost. Across the
middle cell, each contribution is affine or identically zero. A
closed optimum can be obtained with endpoint choices, using the
same position for repeated adjacent cells. Moving an excluded endpoint
inward by a quarter millisecond can increase a single jump by at
most a quarter millisecond, since every move is leftward or zero.
The resulting half-millisecond slack suffices for both jumps. This
establishes the exactness of the endpoint witness construction for
all tested tags. A right-limit witness need not itself fit every
smaller positive slack. The theorem certifies existence there.

## Two different searches

The reduced search starts with a middle row over the entire recording.
It stores changes to counts and sums due to replacing a prefix or a
suffix. For O and S counts $n,m$ and sums $v,w$, the four additive
coordinates are $(v,v-n,-w,m-w)$. The [prior strict mean
test](bounded.md) ensures both final means lie between zero and one
for all assignments. An earlier prefix with no larger coordinate
can replace a later one, leaving at least as much room for the
suffix. Use the reverse order for suffixes. During each scan we keep
a list of undominated vectors for comparisons with future cuts.
Once a cut has been retained for evaluation it stays in the output
list, even when superseded for comparisons with future cuts. This
preserves shorter prefixes and suffixes needed for the dwell bound.
If the strict test fails, the search only removes redundant copies
where the label strings agree. Rational comparisons use integer
cross products.

The separate NumPy verifier reconstructs labels from the change table.
It determines feasibility by projecting both endpoints of the
trimmed middle interval to each outer interval. It checks each reported
witness directly. It then visits all cut pairs apart from identical
label plateaus, retaining their earliest left cut and latest right
cut. Each candidate is compared with the claimed optimum at the
smallest tested budget admitting it and the largest dwell allowing
it. All looser settings follow from the separately checked order of
the claimed minima, including ties. Signed products use the checked
bound $4N^4<2^{63}$. Single-change witnesses receive a separate
check. No dominance test from the reduced search is used here.

| Domain | Feasible triples at largest tested budget | Reduced evaluations | Independent comparisons |
|---|---:|---:|---:|
| Continuous | 334,178 | 11,902,437 | 83,279,606 |
| Eleven points | 18,634 | 5,087,195 | 168,255,832 |
| Total | 352,812 | 16,989,632 | 251,535,438 |

These operation counts reuse candidates across the three dwell bounds
and the smaller budgets. They exclude construction, pruning and witness
verification. No elapsed-time advantage is inferred.

## Results against one change

For every row the first three counts give the number of series out
of fourteen with a strictly smaller minimum. The last count gives
how often the minimum rose strictly from dwell 1 to 300.

| Domain and budget in ms | 1 | 60 | 300 | Dwell effect |
|---|---:|---:|---:|---:|
| Continuous, 0 | 0 | 0 | 0 | 0 |
| Continuous, right limit at 0 | 5 | 5 | 4 | 3 |
| Continuous, 80 | 14 | 14 | 12 | 8 |
| Continuous, right limit at 80 | 13 | 13 | 12 | 7 |
| Continuous, 100 | 14 | 14 | 13 | 7 |
| Eleven points, 1000 | 14 | 14 | 8 | 12 |
| Eleven points, 2000 | 14 | 14 | 14 | 8 |

No recorded sign changes in these settings. With the five synthetic
scores $(-1,-1,-1,0,0)$ and rows OSSOS and SOSOO the one-change
minimum is $1/6$. Cuts 1 and 4 with the first row on both ends give
OOSOS and $-1/6$. The example shows that the observed sign stability
does not follow from the model.

The Lean results concern real threshold conditions and the comparison
of shares. The cut search, timing tables and numerical optima have
separate computational checks.
