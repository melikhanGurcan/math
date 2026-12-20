# When does a mixture obstruct the exact minimum?

[Paper, Sections 19–26](../../preprints/timing-blocks/paper.pdf) · [Design record](ratio-plan.md) · [Earlier search](slice.md) · [Formal equivalence](../../lean/IntervalCertificates/PairedRatioComplete.lean)

With two changes of row, can a linear scan recover the minimum of a
difference of means without listing count pairs or knowing the answer?
Sometimes a convex mixture rules out a single certificate, even when a
split into two subfamilies settles the discrete problem.

## A three-position example

Take label rows OSO and OSS and scores $(1,-1,0)$. Only the last label
can change. The possible statistics $(n,m,v,w)$ are $(2,1,1,-1)$ and
$(1,2,1,-1)$. Their contrasts $v/n-w/m$ both equal $3/2$. Averaging
the statistics first gives $(3/2,3/2,1,-1)$ and a contrast of $4/3$.
This rules out a global centre certificate at $3/2$. Condition on the
last label instead. Each child needs just one point check.

This is trial 275, using zero-based trial numbers. Its full proof is
in [ratio.json](ratio.json) under earlier → records → 275. The other
strict obstruction, trial 205, has minimum $11/15$. It needs several
splits in the reported tree.

## Check the tables

Run with Python 3.11 or newer in this directory. All scripts use only
the standard library. The two generated panels are synthetic.

~~~sh
python3 -IB ratio.py | cmp - ratio.json
python3 -IB ratio.py --full | cmp - ratio-full.json
python3 -IB ratio-affine.py | cmp - ratio-affine.json
python3 -IB ratio-direct.py
~~~

The first three commands also work with -IBO. The [main search](ratio.py)
generates rows and scores from the [specified seeds](ratio-plan.md).
The function named **solve** reads no files. It receives no stored path,
answer, count pair list or table of possible schedules. The earlier
two-interval test serves for selection and comparison only.
The [full table](ratio-full.json) includes the additional panel.
The [affine alternative](ratio-affine.py) also reads the main search and
[direct checker](ratio-direct.py) for common functions. Its
[table](ratio-affine.json) includes the 27 selected profiles and two
further exploratory checks.

For a single experiment, put the following in a file in this directory.

~~~python
from pathlib import Path
import runpy

folder = Path(__file__).resolve().parent
search = runpy.run_path(str(folder / "ratio.py"))
proof = search["solve"](["OSO","OSS"], [1,-1,0])
print(proof["proof"])
~~~

## From a trial value to a proof

A schedule picks two cuts $0\le t<u\le N$ and rows $i,j,k$ for
the three successive parts. The path is $[t,u,i,j,k]$. Repetitions
and empty first or last parts are allowed. X positions contribute
to neither mean. For a finite family with positive counts write

$$
G_i(r)=v_i-\tau n_i-rw_i,\quad d_i(r)=rm_i-n_i.
$$

All mixtures meet the target $\tau$ if and only if every pair segment
does. This is also equivalent to finding a common $z$ at each ratio
$r$ between the smallest and largest $n_i/m_i$, such that every
$G_i(r)+z d_i(r)$ is nonnegative. At a mixture's own ratio its mixed
cost equals $n(\Delta-\tau)$.

A piece $[l,u]$ has centre $z=(a+br)/(c+dr)$ with positive denominator.
If the cleared cost is $Q(r)=Ar^2+Br+C$, its three checks are

$$
Q(l),\quad Alu+B(l+u)/2+C,\quad Q(u).
$$

Each is linear in the row statistics. This lets a [linear scan](slice.md)
test a proposed piece against every schedule. A failed coefficient brings
in a previously unseen row. A negative mixture for the observed rows
triggers an exhaustive partition on one position where the two paths
differ. If any child improves the target, restart with that witness.
An intermediate mixture at a trial target may cease to obstruct the
actual minimum. Each retained split includes a strict obstruction at
the final value of its own node.

The affine method supports the lower convex hull of the points
$(n_i/m_i,G_i(r)/m_i)$ by a spanning pair. Intersecting the affine
support conditions gives that pair's interval. A single stationary
cut there suffices. In three lifted dimensions, only hull edges are
needed. This gives at most $6M-12$ affine Bernstein pieces on the
actual ratio range for $M\ge3$ observed rows, whenever no mixture
violates the target. The implementation tries all spanning pairs,
so the size bound does not imply a linear construction time.
The conservative search range may add two constant tails.

The fractional method cuts at observed ratios and exact interior
pair tangencies, tries constant and individual active bounds and
bisects if necessary. Section 25 proves termination. There is no
uniform depth limit in the program. Both variants can face many
restarts and exponentially many restricted families.

## Results and checks

| Profiles | Earlier two-interval certificates | Single global certificate | Split at final target | Empty class possible |
|---|---:|---:|---:|---:|
| Earlier 640 | 374 | 25 of the 27 open cases | 2 | 239 |
| Additional 1,024 | 601 | 714 of all 724 defined cases | 10 | 300 |

On the first row the new searches are restricted to the 27 open cases.
Both certify all 27. On the second row only the fractional search was
run for every profile. It covers all 724 defined cases, including 123
left open by the earlier method. All 300 potential empty classes are
rejected. The earlier method was extended to the larger score alphabet
without changing the rule for centre selection.

| Search on the 27 | Total pieces | Linear scans | Largest scan count on one profile |
|---|---:|---:|---:|
| Affine | 148 | 937 | 189 |
| Fractional | 127 | 844 | 194 |

The fractional method used fewer scans in 16 cases, more in eight and
the same number in three. On the additional defined profiles it used
37,943 scans and produced 3,093 final pieces. The most expensive profile
took 2,340 scans. There were 960 mixture encounters including subproblems
and tentative targets. The counts exclude the earlier comparison routine.
The methods perform different work per scan.

The direct checker enumerates 423,282 earlier paths and 2,288,389
additional paths, collapsing repeated label strings. It checks
the older selection against the original search, compares exact
minima and verifies the new proof trees against actual labels.
For each row it evaluates the cleared function at endpoints and the
midpoint to recover all coefficients, and tests an interior minimum
separately. Nine altered proofs are rejected. The main search supplies
certificates to this checker, but does not compute its reference minima.

## Further finite families

For $k$ contacts, the rational family in Section 23 needs exactly $2k$
affine or $k+1$ fractional Bernstein pieces. The **contacts** entries
give $[k,2k,k+1,g]$ where $g$ counts the pieces returned by the greedy
support construction. At the ten tested sizes it uses one extra piece
beyond the affine minimum.

A second check uses Random(2026122102) to draw 240 finite families.
Draw a size from 1 to 10, then draw both counts independently from 1
to 9 and both sums independently from −7 to 7 using inclusive randint.
Remove duplicate vectors. At the least observed contrast, the algorithm
returns 217 certificates and 23 violating pairs. These agree with
the direct quadratic test and the exact rational order test of
Section 21. These general vectors need not arise from an acoustic model.

## Reading a proof

* A **proof** gives its **value** as a rational string and an attaining
  **path**, or **empty** with a path exhibiting an empty class.
* A **pieces** row is $[l,u,a,b,c,d]$. Boundaries are rational strings
  and the four centre coefficients are primitive integers.
* At a split, **pair** gives two paths and the mixture weight on the
  second. The **position** is zero-based. The **children** field
  lists O, S and X. A null child has no feasible path.
* **work** reports primitive linear scans counted separately at each
  node, search rounds and any trial pairs. Counts include discarded
  subtrees. The additional panel stores only its final split cases.
  Each panel's SHA-256 covers successive compact, sorted-key JSON lines
  of the form [trial,result] for every invocation of the new search.
  The direct replay rebuilds and checks these records.

## Scope

The [pair criterion](../../lean/IntervalCertificates/PairedRatio.lean),
[quadratic test](../../lean/IntervalCertificates/PairedRatioTest.lean),
[affine completeness](../../lean/IntervalCertificates/PairedRatioComplete.lean)
[piece lower bounds](../../lean/IntervalCertificates/PairedRatioSize.lean)
and [attainment](../../lean/IntervalCertificates/PairedRatioExact.lean)
have Lean proofs. The three-dimensional count uses the classical
polytope edge bound in de Berg, Cheong, van Kreveld and Overmars,
[Computational Geometry, third edition](https://doi.org/10.1007/978-3-540-77974-2),
Theorem 11.1. The geometric argument, rational cuts and search logic
are given in the paper. The numerical runs have separate checks.
The samples give no field accuracy or general timing guarantee.
