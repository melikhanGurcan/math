# How interval uncertainty changes a delay certificate

A box enclosing the [conditioned delay witness](../conditioned-delay/README.md) preserves its optimal radius. A positive width can still remove every shortest certificate of the exact slice. For a family of shifted boxes the radius is the maximum of three affine functions plus the original radius. At one breakpoint widening the box leaves this radius unchanged but increases the shortest certificate from three to four model rows.

These are exact statements about a synthetic linear program. They concern model compatibility and give no guarantee about detecting sources in field measurements.

## Coordinates and counting convention

Use the 26 signed rows $M_i x\le b_i(t)+w_i R$ of the [delay model](../full-delay-axis/profile.py), with indices starting at zero. Minimize $R\ge0$. For $-23/6\le t\le20/3$ put

$$
r=(t+5)/10,\quad q=(r-7/60)/(7/6-7/60),\quad
s=(-52+77q)/15,\quad y=(293-763q)/60,
$$

$$
x^*=(1/3-5r-s,\ y,\ -7/3-r-2s,\ -5,\ 2r-4/3,\ s).
$$

Write $g_i=b_i(t)+w_i r-M_i x^*$. All slacks are nonnegative by affine interpolation between endpoints. The tight rows throughout the interior are $6,23,16,24,19$. Extra rows $13,14,21$ are tight on the left and $12,15,20$ on the right. Weights $1/10$ on each of $16,19,23,24$ cancel all columns and normalize to $\sum w_i\lambda_i=1$, proving the unrestricted optimum $r$.

Let $J=(0,2,5)$, and constrain $x_J-x^*_J$ to a box. For a nonnegative multiplier $\lambda$ on the model rows, require normalization and cancellation in columns $1,3,4$. Denote the residual on $J$ by $v=(\lambda^T M)_J$. Summing inequalities gives the lower bound

$$
R\ge r-\lambda^T g+\min_{\Delta\text{ in the box}}v\cdot\Delta.
$$

A positive residual uses the lower bound of its coordinate, a negative one the upper. The compensating multiplier is the residual's absolute value. The **model size** counts positive $\lambda_i$. The **total size** also counts each compensating inequality, including at a fixed coordinate encoded by two opposite inequalities. A shortest total certificate never needs both opposite inequalities. The two sizes are minimized separately.

## Boxes containing the witness

Take $-\ell_j\le x_j-x^*_j\le h_j$ with $\ell_j,h_j\ge0$ for $j\in J$. Since $x^*$ remains feasible the optimum is $r$. The loss for a specified multiplier relative to $r$ is exactly

$$
\lambda^Tg+\sum_{j\in J}\big(\max(v_j,0)\ell_j+\max(-v_j,0)h_j\big).
$$

For instance, weights $(1,2,1)/7$ on $6,16,19$ lose $(\ell_0+2h_2+3h_5)/7$. Weights $(1,1,2)/9$ on $6,23,24$ lose $(2h_0+\ell_2)/9$. The latter triple remains exact for arbitrary widths in coordinate 5 whenever $h_0=\ell_2=0$. With coordinates 0 and 2 fixed and coordinate 5 strictly interior it is the only shortest model support for interior $t$.

Only whether each side touches the witness matters. Write **F** for fixed, **I** for strictly interior, **L** for lower side only and **U** for upper side only. Each column below counts patterns among the $4^3=64$ ordered choices. These counts carry no probability interpretation.

| Minimum model size | Minimum total size | Left endpoint | Interior | Right endpoint |
|---:|---:|---:|---:|---:|
| 2 | 3 | 32 | 0 | 32 |
| 3 | 4 | 14 | 24 | 20 |
| 4 | 4 | 18 | 40 | 12 |

At the left endpoint the pair $14,21$ works exactly when $h_5=0$. At the right endpoint the pair $15,20$ works exactly when $\ell_5=0$. When all six widths are strictly positive, the unique shortest support is $16,19,23,24$ everywhere on the closed interval. In particular, three model rows in the interior need not save a single inequality when the box is counted.

## Shifted boxes and an exact radius formula

Let $d,a,b,\ell,h\ge0$ and impose

$$
-d-a\le x_0-x^*_0\le-d,\quad d\le x_2-x^*_2\le d+b,\quad
-\ell\le x_5-s\le h.
$$

The opposite shifts of coordinates 0 and 2 are coupled. No claim about arbitrary translations is needed. If $d>10+x^*_0$, row 0 requires $x_0\ge-10$ and the problem is infeasible. Otherwise the minimum is

$$
R^*=r+p,\qquad
p=\max\left\{\frac d3,\ \frac{3d-3h-2r}{7},\ \frac{3d-8r}{7}\right\}.
$$

The following lower bounds give the three terms, in order. Weights follow the row order. Each residual is displayed on $J$.

| Term | Model rows | Weights | Residual | Model / total size |
|---|---|---|---|---|
| A | 6, 23, 24 | $(1,1,2)/9$ | $(-2,1,0)/9$ | 3 / 5 |
| B | 6, 18, 24 | $(3,1,2)/7$ | $(-3,0,-3)/7$ | 3 / 5 |
| C | 6, 17, 18, 24 | $(1,1,1,1)/7$ | $(-2,1,0)/7$ | 4 / 6 |

Indeed $g_{17}=6r$ and $g_{18}=2r$. For a matching primal solution put

$$
z=\min\{h,2r,\max(0,2(d-3r)/9)\},\quad u=d-3p-z,
$$

$$
x=x^*+(-d,-3u-z,d,0,u,z).
$$

**Feasibility proof by finite reduction.** Replacing $h$ by $k=\min(h,2r)$ leaves $p,z$ unchanged because B equals C at $h=2r$ and decreases thereafter. On $7/60\le r\le7/6$, $0\le d\le10+x^*_0$, $0\le k\le2r$, the solution is affine on each closed region below.

| Region | $p$ | $z$ | Vertices |
|---|---|---|---:|
| $d\le3r$ | $d/3$ | $0$ | 10 |
| $3r\le d\le3r+9k/2$ | $d/3$ | $2(d-3r)/9$ | 6 |
| $3r+9k/2\le d$ | $(3d-3k-2r)/7$ | $k$ | 6 |

These are bounded polyhedra in three variables. Every vertex is the intersection of three independent boundary planes. The checker enumerates all such intersections, filters by the defining inequalities and verifies all 26 slacks and the box at each retained vertex. Affinity gives feasibility on each entire region. The reference output lists every retained triple $(r,d,k)$, including repetitions between regions.

**Shortest certificates for $d>0$.** At the displayed solution all model slacks other than $0,6,17,18,23,24$ are strictly positive. In the vertex check each such slack is positive at every vertex with $d>0$, and any convex representation of a point with $d>0$ uses at least one such vertex. The six remaining slacks in order are

$$
10+x^*_0-d,\quad 0,\quad 6r-3z,\quad 2r+7p-3d+3z,\quad 9p-3d,\quad 0.
$$

The enumeration below on these six rows gives A, B, C and two other candidates with model supports $17,18,24$ and $17,23,24$. Both require row 17 tight and the lower side of coordinate 5 tight. That would require $z=2r>0$ and $z=-\ell\le0$ simultaneously. The remaining candidates are optimal exactly when their terms attain the maximum. If A or B wins, including ties, the minimum sizes are 3 and 5. If C wins strictly, they are 4 and 6. For $d=0$ use the contact table instead.

For fixed $r,d$ the gain from increasing $h$ ends at

$$
h_* = \min\{2r,\max(0,2(d-3r)/9)\}.
$$

The radius has slope $-3/7$ for $0<h<h_*$ and zero above. For $d>0$, ties occur on the winning portions of $d=3r+9h/2$ (A and B, $h\le2r$), $h=2r$ (B and C, $d\ge12r$), and $d=12r$ (A and C, $h\ge2r$). These descriptions are restricted to the feasible domain. All three tie at $d=12r,h=2r$ when feasible.

For example, take $t=0,d=7$ so that $r=1/2$. At $h=0$ the minimum radius is $47/14$. At $h=1$ it is $41/14$, with B and C both optimal. At $h=2$ it is still $41/14$ but only C remains among the listed candidates. The smallest model support increases from three to four while the radius stays constant.

## Why the support search is complete

At positive optimal radius every optimal normalized certificate uses only inequalities tight at any chosen optimal witness. Consider nonnegative cancellations among those rows, including the active box sides. A cancellation decomposes into positive multiples of support-minimal cancellations by subtracting a contained minimal one until a coefficient vanishes and repeating. At least one summand must have positive radius mass. It can be normalized and has no larger support under either convention. This also handles zero-mass cancellations such as row 0 against a box side.

A minimal cancellation with positive radius mass cannot use both opposite box normals. On the columns without a compensating box row its model multipliers have nullity one on their support. Otherwise an independent kernel perturbation extends uniquely to the compensating coefficients and can be followed in one direction until an entry vanishes, contradicting minimality. Thus the checker tries all subsets of $J$ on which to require cancellation in addition to columns $1,3,4$. For each selection of $m$ columns it tests model supports of size at most $m+1$. It solves for a positive null vector by fixing the final entry at one, normalizes by radius mass and reconstructs the residual. Conversely such a one-dimensional cancellation completed with its required side rows is minimal. Candidates with incompatible side signs are filtered out.

The [reference output](expected.json) groups patterns in coordinate order $0,2,5$. It lists the model supports attaining each minimum separately and the normalized rays before the side filter. These finite lists enumerate supports and minimal cancellations, without counting arbitrary mixtures of multipliers.

## Reproduction

Run from this directory with Python 3.11 or later. The [checker](check.py) reads only the model constants from the adjacent source file. It uses standard-library exact rational arithmetic and active checks under both interpreter modes.

~~~sh
python3 -IB check.py | diff -u expected.json -
python3 -IBO check.py | diff -u expected.json -
~~~
