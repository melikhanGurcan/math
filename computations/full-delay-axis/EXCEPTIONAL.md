# The isolated shortest certificate

Vary one measurement centre as $3-t$ and number signed rows from zero. At
$t_0=64/3$ the optimal radius is $3$. Take the feasible point
$(-10,-18,-40/3,5,14/3,9)$. Exactly ten inequalities are tight.

Write $a=u_{11}$, $b=u_2$, $c=u_{20}$ and $d=u_{16}$ for a normalized
optimal multiplier $u$. Complementarity forces every other slack row to
have zero multiplier. The six cancellation equations give the following
complete list of potentially nonzero coordinates.

| Row | Multiplier |
|---|---|
| 0 | $a+5b+c+3d$ |
| 2 | $b$ |
| 7 | $a+6b+c+3d$ |
| 11 | $a$ |
| 12 | $2a+7b+2c+3d$ |
| 15 | $b+c$ |
| 16 | $d$ |
| 19 | $3a+12b+3c+6d$ |
| 20 | $c$ |
| 23 | $d$ |

The normalization is $13a+50b+17c+27d=1$ with $a,b,c,d$ nonnegative.
Conversely every such quadruple gives an optimal multiplier. The coordinates
are recoverable directly, so this describes a three-dimensional simplex.
Its vertices are the four cases in which a single coordinate is positive.

| Coordinate | Value at the vertex | Score slope | Support size |
|---|---|---|---|
| $a$ | $1/13$ | $3/13$ | 5 |
| $b$ | $1/50$ | $6/25$ | 6 |
| $c$ | $1/17$ | $3/17$ | 6 |
| $d$ | $1/27$ | $2/9$ | 6 |

Rows 0, 7, 12 and 19 occur in every solution. The other six contribute

$$
[a>0]+[b>0]+[c>0]+[b+c>0]+2[d>0].
$$

All support sizes from five to ten occur. Only the first vertex has size
five. For any point of this simplex its dual score at an arbitrary $t$ is

$$
3+(3a+12b+3c+6d)(t-64/3).
$$

On the left, only the minimum-slope vertex can still be optimal. On the
right, only the maximum-slope vertex can still be optimal. Every other
point in the simplex is therefore optimal **only** at $t_0$. In particular,
following just the affine pieces of the optimal radius misses the unique
five-row certificate. Neither adjacent piece uses it.

The Lean statements are in the namespace `IntervalCertificates.Exceptional`.
The results `parametrization`, `coordinates`, `support`, `spectrum`,
`shortest`, `pointOnly`, and `shortestPointOnly` give the stated
identities and uniqueness. The simplex terminology follows from the
explicit invertible coordinates on the weighted simplex.
