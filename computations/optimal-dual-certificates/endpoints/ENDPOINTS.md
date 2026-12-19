# Optimal multipliers at the ends of a simultaneous centre shift

For the 26-row system with shifts given by `IntervalCertificates.Room.together`, let
$R(t)$ be the minimum nonnegative radius satisfying
$Mx \le b(t) + w R$ for some real $x$. Rows and observation centres are
numbered from zero. The shift adds $t$ to centres 2 and 5.

Write $a=-168/17$, $c=540/17$ and $T=47/17$. The exact value level set is

$$
R(t)=T \quad\Longleftrightarrow\quad a\le t\le c.
$$

At either endpoint the minimum support is six. At $a$ two distinct
normalized multipliers attain this minimum. At $c$ only one does, even
though the optimal multiplier itself is nonunique at both ends.

Consequently, within the level set of $47/17$, the normalized optimal multiplier is unique on $(a,c)$, while the shortest normalized optimal multiplier is unique on $(a,c]$. [Formal statements and proofs](../../../CONTENTS.md#supplement-on-endpoint-certificates)

## Witnesses

Use $x(t)=(-10,-234/17,(170t-1860)/177,5,62/17,137/17)$.
At each endpoint the columns below give the active row order, the
common multiplier $u$, and the alternative $v$. All omitted entries vanish.

| Shift | Active rows | $17u$ | Alternative |
|---|---|---|---|
| $a$ | 0,4,7,12,15,19,20,23 | 1,0,1,2,1,3,1,0 | $43v=(4,1,5,6,0,10,0,1)$ |
| $c$ | 0,5,7,12,15,16,19,20 | 1,0,1,2,1,0,3,1 | $18v=(1,1,0,1,2,1,2,2)$ |

The script checks primal feasibility and the active rows by substitution.
Each multiplier $z$ is nonnegative and satisfies $M^Tz=0$ and $w^Tz=1$,
so $-b(t)^Tz$ is a lower bound on $R(t)$. The three lower bounds are
$T$, $T+(a-t)/43$ and $T+(t-c)/18$, respectively. The latter two are
strictly above $T$ outside the interval on their respective sides.
Every primal slack at $T$ is affine in $t$ and nonnegative at both ends,
which gives the matching upper bound throughout the closed interval.

## Exhaustion of the dual optima

Any normalized optimal $z$ has zero pairing with the nonnegative slack
vector. Hence its support lies in the active rows. The first seven active
rows of the augmented matrix $[M\, w]$ have determinant $17$ at $a$ and
$-16$ at $c$. The seven balance and normalization equations on the eight
active components therefore have a one-dimensional solution space after
translation. The solutions are $z=(1-p)u+pv$ for real $p$. Each witness
has a positive coordinate that vanishes in the other, forcing
$0\le p\le1$. Conversely all such combinations are optimal.

Strict mixtures have support eight. The possible support sizes are
$\{6,8\}$ at $a$ and $\{6,7,8\}$ at $c$. In the open interval the active
set for $x(t)$ is exactly the intersection of the two endpoint active sets.
It consists of the six common rows. Their augmented rows are independent
by the left minor, so $u$ is the unique normalized optimal multiplier there.

## Reproduction

From this directory in the repository, run both checks with Python 3.11 or later. The second uses the parent directory’s matrix and solver.

```sh
python3 -I -B check_endpoints.py | cmp - endpoints.json
python3 -I -B verify_supports.py | cmp - subsets.json
```

The script uses exact rational arithmetic. It checks the finite identities
above. The deductions for real parameters use the arguments in this note.
No claim is made about the exact value outside the interval beyond the
stated lower bounds.
