# Can a timing change reverse the contrast?

[Paper, Sections 12–14](../../preprints/timing-blocks/paper.pdf) · [Plan](sign-plan.md) · [Lean](../../lean/IntervalCertificates/PairedSign.lean) · [Grid](sign.json) · [All settings](sign-full.json) · [Sources and attribution](README.md)

Each of seven AMI meetings supplies two dependent comparisons. We
keep ES2011a separate from the six earlier meetings. All fourteen
contrasts are positive **at zero offset**. Under a common offset,
the minimum is already negative for both ES2008a series. The sign
comparisons in [the previous study](double.md) concern the minima
with one versus two changes. Here we compare every schedule to the
original alignment, including constant schedules.

## Reproduction

In this directory, use Python 3.11 or later. The first three commands
need only the standard library. The last needs NumPy.

~~~sh
python3 -IB sign.py --synthetic
python3 -IB sign.py | cmp - sign.json
python3 -IB sign.py --full | cmp - sign-full.json
python3 -IB sign-direct.py
~~~

The full calculation writes progress to standard error. Repeating
with -IBO produces the same tables. The independent check reads the
frozen inputs and the reported results, with no import of the forward
search. It compares all linear minima, including ties. It minimizes
over the last cut first by accumulating suffix minima in reverse order.
Each signed 64-bit calculation is preceded by a bound on the full cost
and all intermediate sums. It also checks witness offsets and contrasts,
and compares the bounds with previous exact minima on the same or
smaller domains. This verifies computations on the given table. It does
not re-extract the table from audio.

## Two ratios

Use the [two-change model](double.md). Allow cuts at the ends,
repeated offsets and at least one retained second between cuts.
Keep X positions in the clock and out of both means. There are no
label exchanges. Write $(n,m,v,w)$ for O and S counts followed by
their respective score sums. Let $h$ be the midpoint of the two means
at zero offset. Orient the scores and centre together so that the
nominal contrast is positive. Compute the ranges $[a,b]$, $[c,d]$
of the two counts. A possible empty class stops this test.

Define $A_r = (v-hn)+r(hm-w)$. At the actual ratio $r=n/m$ the
value is $n$ times the contrast. For each assignment this is an
affine function of $r$. Hence the smaller of the two minima at
$a/d$ and $b/c$ gives a lower bound $\delta$ on the actual value,
even if the extrema for the two counts come from different schedules.
A positive $\delta$ gives a contrast at least $\delta/b$. Strict
separation of the means at $h$ implies this certificate. The converse
fails in a six-position example. In another example even an optimally
chosen centre can fail despite a uniform contrast at least $1/7$.

For $N$ retained seconds and $H$ offset cells, each of eight additive
minima takes $O(NH)$ arithmetic operations. Space in this implementation
is $O(NH)$ for the tables plus $O(H)$ working state. Python integers
handle the scaled costs. For a fixed middle cell, allow either outer
cell whenever the pair admits a jump of at most the budget. These
index windows have nondecreasing endpoints. Sliding minima give
the best prefix ending at each new cut, and the best suffix at the
corresponding second cut. Keep the best prefix difference seen so far,
subtracting the cost of the replaced middle prefix. See Theorem 7 for
the recurrence. The complexity concerns the eight scans, separate
from input decoding, optional checks and witness selection.

Allowing the jumps individually enlarges the family at 100 ms.
It forgets the shared middle offset and the sum constraint. At
2000 ms the budget allows all triples. With integer boundaries,
a distinct half-open pair qualifies exactly when its closed gap is
strictly below the integer budget. Trimming an omitted right endpoint
by a quarter millisecond implements the same comparison. The uniform
grid consists of closed points, so equality counts. For an explicit
witness always check the original sum and one common middle offset.

## Results and table fields

| Offset choices | Budget in ms | Separate at midpoint | Two ratios certify | Both signs witnessed |
|---|---:|---:|---:|---:|
| Continuous | 2000 | 4 | 12 | 2 |
| Continuous, enlarged for bounds | 100 | 11 | 12 | 2 |
| Eleven points | 2000 | 5 | 12 | 2 |

The two failures in each setting are ES2008a. In ES2011a with ten
lags, the full continuous lower bound is $349436845/2368265944$.
At eight lags it is $136309373/2368265944$. The preassigned centre
was retained in every meeting. There is no probability or field
detection interpretation. The AMI Consortium is credited for the
AMI Meeting Corpus under CC BY 4.0 as described in the source record.

* Within each panel, meeting and quota, the key combines the domain
  and budget in milliseconds. Continuous cells follow cells.json.
  Grid indices increase in steps of 100 ms from −500 to 500.
* Each forms entry gives four integer coefficients and a result
  $[f,t,u,i,j,k]$ with minimum cost, cuts and cell indices. Ties
  prefer smaller $t$, then larger $u$, then smaller $(i,j,k)$.
  Entries correspond to $n,-n,m,-m$, both centred terms, then
  $A_{a/d}$ and $A_{b/c}$. The centred costs are multiplied by the
  denominator of $h$. Endpoint costs have the additional respective
  factors $d$ and $c$.
* nominal and centre give the original contrast and midpoint.
  separate requires both centred minima positive. line_minimum is
  $\delta$ and margin is $\delta/b$ if positive. observed gives
  a feasible contrast, the five indices and three offsets in
  **quarter milliseconds**. This witness need not be optimal.
  Candidates include the eight minimizers, constants and applicable
  previously stored exact optima. The certificate itself uses only
  the additive minima.
* A failed bound alone leaves the conclusion open. A feasible zero
  defeats strict preservation. A feasible opposite sign plus the
  nominal result proves both signs. If an empty class is possible
  in the enlargement, the program makes no decision on the true
  family.

The synthetic section includes 243 small direct comparisons, the prior
five-position reversal, failure of strict separation, a failed midpoint
rescued by a different centre and a possible empty class. The backward
check also enumerates all 1,680 schedules for the twenty-position
obstruction in Section 12. These illustrative examples were selected
to test the method. The Lean file formalizes the ratio identity,
margin, single-jump implications and minimum recurrences. It does
not check the deque implementation, empirical tables or choice of centre.
