# Exact minima under two changes in annotation timing

[Paper, Sections 15–19](../../preprints/timing-blocks/paper.pdf) · [Fixed plan](slice-plan.md) · [Count and ratio proofs](../../lean/IntervalCertificates/PairedSlice.lean) · [Two-interval certificate](../../lean/IntervalCertificates/PairedTilt.lean) · [Source and attribution](README.md)

We reuse the frozen [labels](cells.json) and [paired scores](features.json)
of seven AMI meetings. Each has two lag quotas. The two domains and both
quotas reuse data. They are dependent comparisons. No new recording was
requested.

## Reproduce the minima with four files

Take [slice-refine.py](slice-refine.py), [slice-refine.json](slice-refine.json),
cells.json and features.json in the same directory. Run Python 3.11 or
later with no third-party packages.

~~~sh
python3 -IB slice-refine.py --replay
~~~

The search itself reads **only** the two input tables and starts at
zero offset. Replay compares the result with the saved certificates.
This is an exploratory analysis developed after the planned calculation.
Neither the earlier exact grid answers nor the old candidate paths
are inputs to this search.

## Reproduce the planned calculation and check both searches

For these commands use the whole directory. The last two commands
require NumPy. The standard-library scripts also run with -IBO.

~~~sh
python3 -IB slice.py | cmp - slice.json
python3 -IB slice-refine.py | cmp - slice-refine.json
python3 -IB slice.py --full | cmp - slice-full.json
python3 -IB slice-direct.py
~~~

The [planned calculation](slice.py) has a [synthetic run](slice.json)
and a [full table](slice-full.json). The latter sends progress to standard
error. The [independent calculation](slice-direct.py) reads the tables
directly. It computes suffix sums, optimizes the second cut before the
first and evaluates the interpolation directly at each retained count
pair. It checks minimum values and attainment, allowing ties. NumPy
uses signed 64-bit integers with a prior magnitude check. The standalone
exploratory calculation uses Python integers and exact fractions.

## Data and domains

Keep the [two-change conventions](double.md). The first, middle and
last lookup offsets apply on retained positions $[0,t)$, $[t,u)$ and
$[u,N)$ with $0\le t<u\le N$. Offsets can repeat. X positions remain
in the clock and neither mean. There are no exchanges. The continuous
domain includes every offset from −500 to 500 ms and the grid includes
eleven points at 100 ms spacing. The total variation budget of 2000 ms
permits every triple. These are changes in annotation lookup time.

A path is $[t,u,i,j,k]$ with zero-based cut and offset indices.
Continuous indices refer to the ordered cells, including the singleton
at 500 ms. Use a cell's left endpoint to recover an actual offset in
milliseconds. The grid uses its own increasing index order. All reported
paths are feasible.

## Planned intervals

With counts and sums $(n,m,v,w)$ in O and S order, write
$\Delta=v/n-w/m$. Use the six minima of $n,-n,m,-m,n+m,-n-m$.
Stop on a possible empty class. Otherwise retain all positive integer
pairs within these ranges. For each centre pair $a,b$ minimize

$$
C_r=v-an+r(bm-w)
$$

over every schedule, at each of nine equally spaced ratios covering the
retained pairs. For each schedule this is affine in $r$. Interpolate the
minima linearly on 1, 2, 4 or 8 equal intervals. Denote the resulting
chord value by $J_{a,b}(r)$. At the actual counts,

$$
\Delta \ge a-b+J_{a,b}(n/m)/n.
$$

Take the best of the four lower bounds at each pair and then the
least across pairs. Adding a knot cannot weaken the result. The first
choice of centres repeats the [previous midpoint](sign.md). The other
three use the two nominal means, the two means at the previous feasible
witness and the constants −1 and 1.

| Planned lower bound | Continuous exact | Grid exact |
|---|---:|---:|
| Midpoint, one interval | 0/14 | 0/14 |
| Four pairs, one interval | 9/14 | 12/14 |
| Four pairs, two intervals | 10/14 | 12/14 |
| Four pairs, four intervals | 10/14 | 12/14 |
| Four pairs, eight intervals | 10/14 | 13/14 |

Exact means equality with a feasible value. The four choices improve
the single midpoint bound strictly in all 28 comparisons. The eight
intervals improve the four-centre single interval in five continuous
and two grid cases. The table uses 1,176 linear minima over 28 settings
and evaluates 19,040 continuous and 11,350 grid count pairs. The largest
remaining difference to a feasible value is about 0.0001633, in TS3008a
with ten lags.

Each record gives six **counts** entries, each consisting of a scaled
minimum followed by an attaining path. The fields **pairs**, **ratios**
and **span** count pairs, count distinct ratios and give the extreme
ratios. The **anchors** list stores centre pairs and nine exact minima
with paths. The **levels** list follows the five table rows, each
giving the lower bound followed by a minimizing retained count pair.
This pair need not be realizable. The **witness** field gives the best
feasible contrast returned by the linear scans and the prior feasible
schedule, followed by its path. The synthetic examples use direct
enumeration. The mixture and single-ratio examples use constant rows.

## Exploratory certificate

For a feasible path let its means be $a,b$ and its count ratio be $k$.
A translation $s$ of both centres adds $s(rm-n)$ to the cost. It leaves
the target $a-b$ unchanged. Use the count extrema to enclose all ratios
in $[L,U]$. Choose one shift for $[L,k]$ and another for $[k,U]$.
Four nonnegative minima, one at each endpoint with the corresponding
shift, prove global optimality. Indeed every schedule has an actual
ratio in one of these intervals and its cost there is $n(\Delta-a+b)$.
The proof needs just the count extrema, the feasible example and those
four inequalities. Section 18 describes the search for the least shifts.

| Domain | Cases | Strict improvements | Other linear scans | Nonzero shift | Exact |
|---|---:|---:|---:|---:|---:|
| Continuous | 14 | 21 | 108 | 5 | 14 |
| Eleven points | 14 | 18 | 102 | 2 | 14 |

The 249 scans count the recorded meeting calculations only. Each
linear scan takes $O(NH)$ arithmetic operations for $N$ positions and
$H$ cells. The four count and four endpoint tests suffice for checking
an already supplied example and shifts. The search may require more
scans or fail. No general speed advantage is claimed.

The follow-up records include the **witness**, its **offsets** in ms
and its **statistics** in $(n,m,v,w)$ order. The first four count
minima give the **ratios** $[L,k,U]$. A **descent** entry records a
strict update. The **base** scan is the final untranslated test at $k$.
The two **sides** record the shift, previous violations, outer endpoint
test and inner test at $k$. Each test stores integer coefficients in
statistics order and then the scaled minimum followed by a path.
The coefficient of $v$ is the positive scale. The **scans** count
excludes the strict updates. The first minimum in the scan order breaks
ties. Different algorithms may return different attaining paths.

### A small certificate to inspect

In ES2011a at ten lags choose cuts 562 and 729, offsets −500, 210 and
−500 ms. The counts range over 158–193 and 609–656. The chosen path
gives $(177,640,111,289)$, hence $a=37/59$, $b=289/640$ and
$\Delta=6629/37760$. The four scaled linear minima below are all zero.

| Ratio | Translation | Integer coefficients on $(n,m,v,w)$ |
|---|---:|---|
| $79/328$ | $-259/480968$ | −7907817600, 1370985671, 12620600320, −3039717760 |
| $177/640$ | $-259/480968$ | −15429888000, 3071702073, 24625561600, −6810506880 |
| $177/640$ | 0 | −15155200, 3018027, 24166400, −6683520 |
| $193/609$ | 0 | −14421120, 3290843, 22995840, −7287680 |

### Limits

The twenty-position control has minimum $1/7$ by a sharp integer
count inequality. The real relaxation gives $2/15$. The three-row
control has positive minimum $1/3$ but a convex mixture with counts
$(4,4)$ gives $-1/2$. Finer subdivisions alone cannot remove this
obstruction. Even stationarity can be misleading. On scores
$(-1,-1,0,1)$ the rows OOSS and OOOS have contrasts $-3/2$ and
$-5/3$. The first passes the untranslated test at its own ratio.

The Lean files prove the interpolation, integer bound, mixture
obstruction, optimality test and shift criteria. They do not certify
the code, data, empirical frequencies or every argument in the paper.
The AMI Meeting Corpus is credited to the AMI Consortium under CC BY 4.0
as detailed in the [source record](README.md). Annotation overlap is a
proxy. No inference about physical source counts or rescue performance
follows from these comparisons.
