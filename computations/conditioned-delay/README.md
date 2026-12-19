# A pentagon exposed by conditioning a delay model

The [synthetic delay problem](../full-delay-axis/README.md) has no direct row copy of a [pentagon chain](../connected-pentagons/README.md). Fixing selected coordinates changes the answer. Throughout one open interval of the delay parameter, a slice has exactly the five active normals of a pentagon up to reflection. The optimal radius stays the same. The shortest certificates change from one four-row vector to five three-row vectors.

All indices start at zero. The parameters and fixed coordinates in this example are constructed mathematically. There is no assumption that sensors can supply those exact values. The result concerns the signed inequalities of one synthetic model.

## Direct row selection is impossible

Consider a chain of length $m\ge1$, allowing the fifth normal of each block to be $(1,-\tau_i)$ with $\tau_i>1$. Any two of the five local normals are independent. Thus all global rows are nonzero and no two are proportional. A direct copy would use at most one sign per unsigned delay row.

For a matrix $K$ let $d(K)$ be the minimum number of nonzero entries of a nonzero vector in its column space. Permuting rows, rescaling rows by nonzero factors, changing coordinates invertibly and dropping redundant columns all preserve $d(K)$.

**Chain.** For a nonzero input with just one nonzero two-coordinate block, at most one of the five local evaluations vanishes. With several nonzero blocks, take the first and last. The first has three exposed rows $A_i,B_i,E_i$ and the last has three exposed rows $A_{j+1},B_{j+1},E_j$. These groups are disjoint. Within each, at least two evaluations are nonzero. Therefore $d(K)\ge4$. Equality follows by choosing one nonzero block perpendicular to one of its normals.

**Delay rows.** For any nonempty subset of the 13 unsigned normals, use the first of the following probes with a nonzero evaluation on that subset. Each probe touches at most three previously untouched normals.

| Probe | Newly touched unsigned rows |
|---|---|
| $e_1$ | 1, 7, 10 |
| $e_2$ | 2, 8, 11 |
| $e_0+e_3$ | 0, 3 |
| $e_0$ | 6, 9, 12 |
| $e_4$ | 4 |
| $e_5$ | 5 |

Thus $d(K)\le3$ for every such selection. This proves the obstruction independently of the right-hand sides. It does not exclude fixing variables, which can shrink the column space.

## A sharp interval for five active rows

Write the constraints as $M_i x\le b_i(t)+w_i r$ with $r\ge0$, exactly as in the [model definition](../full-delay-axis/profile.py). Let $g_i$ denote right side minus left side. Consider the ordered signed rows

$$
P=(6,23,16,24,19).
$$

The equalities $g_i=0$ on $P$ give, with $s=x_5$ and $y=x_1$,

$$
t=10r-5,\qquad x=(1/3-5r-s,\ y,\ -7/3-r-2s,\ -5,\ 2r-4/3,\ s).
$$

Indeed row 6 fixes $x_3$. Rows 23 and 16 then give $x_4,x_2$ by subtraction and substitution. Row 24 gives $x_0$ and row 19 fixes $t$. Two sums of the remaining slacks are

$$
g_{13}+g_{14}+g_{21}=20(r-7/60),\qquad
g_{12}+g_{15}+g_{20}=2(7/6-r).
$$

Feasibility requires $7/60\le r\le7/6$. At the endpoints the following witnesses satisfy all 26 inequalities.

| $t$ | $r$ | $s$ | $y$ | Extra tight rows |
|---|---|---|---|---|
| $-23/6$ | $7/60$ | $-52/15$ | $293/60$ | 13, 14, 21 |
| $20/3$ | $7/6$ | $5/3$ | $-47/6$ | 12, 15, 20 |

Interpolate $s,y$ affinely in $r$. Every slack interpolates, and the two sets of extra tight rows are disjoint. Thus throughout the open interval only $P$ is tight at the displayed witness. At either endpoint a nonnegative sum of three slacks must vanish, so no witness can have exactly $P$ tight there. This proves sharpness for the given ordered rows.

Rows $16,19,23,24$ with weights $1/10$ each cancel all six columns and have weighted normalization one. Since the rows are tight, their lower bound equals $r$. The witness therefore solves the unrestricted problem and any slice containing it. In the open interval any optimal normalized multiplier is supported on $P$ because the weighted slack sum vanishes. The five full normals have rank four. The one-dimensional nullspace and normalization give a unique optimal multiplier of support four.

## What changes after fixing coordinates

For each parameter in the interval, fix $x_0,x_1,x_2,x_5$ at the interpolated witness. Move their contributions to the right-hand sides and keep $x_3,x_4$ free. The projected normals on $P$ in the stated order are

$$
(-1,0),\quad(-1,2),\quad(1,1),\quad(1,-1),\quad(-1,-2).
$$

These are the one-block normals reflected in the first coordinate. The radius weights are $(0,3,3,3,1)$. Every nonzero nonnegative cancellation on $P$ has positive weighted sum since row 6 alone cannot cancel. Dividing by that sum transfers the support of each pentagon certificate to the slice. Conversely, division by the ordinary sum transfers the support back. The correspondence concerns cancellation rays and supports. The two primal systems have different right-hand sides and normalization weights.

Inside the open interval the five inclusion-minimal supports, all shortest, are

$$
\{6,16,19\},\ \{6,16,24\},\ \{6,23,24\},\ \{16,19,23\},\ \{19,23,24\}.
$$

For example the first triple has weights $(1,2,1)/7$. It fails cancellation in column 0 if that variable is freed. Column 1, however, vanishes on all five rows. Freeing $x_1$ preserves the interior result. In fact, among the 64 coordinate choices for this particular $P$, only the free sets $\{3,4\}$ and $\{1,3,4\}$ produce rank two with five pairwise independent normals. The minimum number of fixed coordinates for that property is three.

At the endpoints with just $x_3,x_4$ free, extra rows become tight.

| Parameter | Unique shortest pair | Other inclusion-minimal supports |
|---|---|---|
| $-23/6$ | 14, 21 | 16 triples |
| $20/3$ | 15, 20 | 17 triples |

To check completeness, on each tight set a nonnegative cancellation with minimal support has nullity one on that support. Otherwise perturb the positive entries in an independent null direction until a coordinate first vanishes. A nonzero smaller cancellation remains and can be normalized since the only active row of weight zero is row 6. Hence in two dimensions at most three entries suffice for each minimal cancellation. Singletons are impossible. Pairs must be opposite, and a triple is minimal exactly when its three cyclic two-by-two determinants are all strictly positive or all strictly negative. Both signs give the same rule of taking absolute values and dividing by the weighted sum.

## Exact reproduction

The [checker](check.py) reads only the five model constants from the adjacent Python source. It tests the probe argument on all 8,191 nonempty unsigned selections, checks the affine identities on an affine basis, checks both endpoints, and lists the normalized minimal multipliers. It also checks a separate rational interior witness at $t=5$ and rejects transfer of the first triple to a larger set of free columns. Use Python 3.11 or later with the standard library.

~~~sh
python3 -IB check.py > observed.json
diff -u expected.json observed.json
python3 -IBO check.py | diff -u expected.json -
~~~

The [reference output](expected.json) gives exact rational values. Interpolation and the rank and support arguments above extend these finite checks to the stated intervals.
