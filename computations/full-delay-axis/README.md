# Optimal certificates along the full delay axis

For the fixed synthetic matrix `sharedRows`, the radius has **14 affine pieces** and **13 knots** over the real line. A normalized optimal multiplier is unique on every open piece. Its full set at a knot is a segment in twelve cases and a tetrahedron in one. Five knots have two shortest multipliers. At all other real parameters the shortest multiplier is unique.

The tetrahedron occurs at $t=64/3$, with radius $3$. The two pieces meeting there both use six signed rows. Two more multipliers attain the optimum only at this point. One uses six rows and the other uses five. Thus retaining only the affine pieces gives the correct value and misses the unique shortest certificate.

## Reproduce the profile

Use Python 3.11 or later in this directory. The program requires only the standard library and reads no precomputed answers.

```sh
python3 -I -B profile.py > observed.json
diff -u expected.json observed.json
```

[The program](profile.py) computes all quantities with integers and rational numbers. [The reference output](expected.json) includes every vertex, a primal witness for each knot, ranks, distinguishing rows and all possible support sizes. Its seven negative controls corrupt dual weights, a score, primal slack or the face description. Finite calculations and the mathematical argument below together justify the classification. Formal theorem coverage is a separate question.

## Model

The six real unknowns form $x$. Pair $j$ consists of rows $2j$ and $2j+1$, with signs $-1$ and $+1$. For each sign $s$ the inequality is

$$
s N_j x \le H_j+s d_j(t)+W_j R.
$$

The arrays `N`, `H`, `D` and `W` appear at the top of the program. Only $d_9(t)=3-t$ varies. For all other pairs $d_j(t)=D_j$. In the signed system $Mx\le b(t)+wR$, the task is to minimize $R\ge 0$. A normalized multiplier satisfies $u\ge 0$, $M^\top u=0$ and $w^\top u=1$. Its score $-b(t)^\top u$ bounds the radius from below. A multiplier is optimal here if the bound is attained. Support counts nonzero signed rows.

## Exact results

The table gives every open interval and the formula $R(t)=mt+b$. Each interval has a single normalized optimal multiplier.

| Open interval | $m$ | $b$ | Support |
|---|---:|---:|---:|
| (−∞, -45) | -1 | -35 | 5 |
| (-45, -27) | -2/7 | -20/7 | 5 |
| (-27, -50/3) | -9/35 | -73/35 | 6 |
| (-50/3, -340/27) | -6/25 | -9/5 | 6 |
| (-340/27, -21/2) | -3/17 | -1 | 6 |
| (-21/2, -14/3) | -2/17 | -13/34 | 5 |
| (-14/3, -61/15) | -1/12 | -2/9 | 6 |
| (-61/15, -23/6) | 0 | 7/60 | 6 |
| (-23/6, 20/3) | 1/10 | 1/2 | 4 |
| (20/3, 39/2) | 2/17 | 13/34 | 5 |
| (39/2, 64/3) | 3/17 | -13/17 | 6 |
| (64/3, 229/8) | 6/25 | -53/25 | 6 |
| (229/8, 263/5) | 2/7 | -24/7 | 5 |
| (263/5, ∞) | 1 | -41 | 5 |

At a knot the smallest listed support size is the minimum. The last column counts distinct normalized multipliers with that size.

| Knot | Radius | Attainable support sizes | Shortest multipliers |
|---|---:|---|---:|
| -45 | 10 | 5, 6 | 2 |
| -27 | 34/7 | 5, 6, 7 | 1 |
| -50/3 | 11/5 | 6, 7 | 2 |
| -340/27 | 11/9 | 6, 7 | 2 |
| -21/2 | 29/34 | 5, 6, 7 | 1 |
| -14/3 | 1/6 | 5, 6, 7 | 1 |
| -61/15 | 7/60 | 6, 7 | 2 |
| -23/6 | 7/60 | 4, 6, 7 | 1 |
| 20/3 | 7/6 | 4, 5, 7 | 1 |
| 39/2 | 91/34 | 5, 6, 7 | 1 |
| 64/3 | 3 | 5, 6, 7, 8, 9, 10 | 1 |
| 229/8 | 19/4 | 5, 6, 7 | 1 |
| 263/5 | 58/5 | 5, 6 | 2 |

## Why the checks cover the entire axis

**Finding candidates.** Starting with the empty set, extend only linearly independent subsets of the 13 unsigned normals, in index order. A first dependence gives a one-dimensional nullspace. Retain it if its coefficients are all nonzero. This visits each minimal dependent subset exactly once because each of its proper prefixes is independent. Each orientation selects signed rows from the signs of the coefficients. Normalize their absolute values using the weights. The 484 orientations yield 446 distinct scores. A monotone upper hull finds intervals, then a separate scan of all scores at every crossing recovers ties that occur at a single point.

**Proving the values.** Every proposed multiplier is checked for sign, cancellation, normalization and affine score. At each knot the program finds a feasible primal witness by solving the active equations, completing them to full rank and averaging distinct feasible vertices. It verifies all 26 inequalities directly. Between consecutive knots, interpolate the two witnesses and radii linearly. Each slack interpolates as well. One multiplier matches both endpoint values, so its score matches the interpolated value throughout. On either exterior ray, keep the nearest witness fixed and extend the affine radius. Every slack and the radius have nonnegative derivative in the outward direction. The matching dual score again proves optimality. These witnesses and bounds establish the profile even without assuming that the candidate search found every possible multiplier.

**Proving the faces.** Let $I$ contain the tight rows of the chosen primal witness. For a bounded open piece it is exactly the intersection of the endpoint tight sets. For an open ray it consists of endpoint tight rows with zero outward slack derivative. Since nonnegative terms in the slack pairing sum to zero at optimality, any attaining multiplier vanishes outside $I$.

Let $q$ be the number of proposed vertices at this parameter. Exact elimination checks

$$
|I|-\operatorname{rank}([M_I\ w_I])=q-1.
$$

The left side is the dimension of the affine space given by cancellation and normalization on $I$. For each proposed vertex there is a distinguishing row where only that vertex is positive. The vertices are therefore linearly independent and their affine hull fills this space. In any affine combination representing a nonnegative multiplier, each distinguishing row forces the corresponding coefficient to be nonnegative. Conversely every convex combination is optimal. Hence the vertices exhaust the optimal face.

**Counting supports.** A convex combination has the union of the supports of its positive-weight vertices. Every nonempty subset of vertices yields its union by taking equal weights. Each union involving multiple vertices is strictly larger than any of the participating supports because of the distinguishing rows. Counting minimal-size vertices therefore counts all shortest multipliers.

At $64/3$, the ten tight rows have augmented rank seven. Ordering the four vertices by slope gives distinguishing rows $20,16,11,2$ respectively. The two interior slopes $2/9$ and $3/13$ correspond to the isolated ties. The five-row multiplier uses rows $0,7,11,12,19$ with weights $(1,1,1,2,3)/13$.
