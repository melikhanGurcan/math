# The size and multiplicity of shortest certificates on a chain of pentagons

A single connected cycle of improving row deletions can coexist with an unbounded gap between the minimum support of a dual certificate and the rounded fractional packing value. The same family gives an exact count of the shortest normalized certificates. The count depends strongly on the length of the chain.

## Results

For each integer $m\ge 1$, the system below has $3m+2$ rows and $2m$ free variables. Its optimal radius is one. Write $s_m$ for the smallest number of nonzero weights of a normalized dual certificate, $p_m$ for the fractional packing number of the improving deletions with unit row capacities, and $N_m$ for the number of distinct normalized certificates with exactly $s_m$ positive weights. Then

$$
s_m=\left\lceil\frac{5m+2}{3}\right\rceil,\qquad
p_m=\frac{3m+2}{2}.
$$

For integers $q\ge 0$ and positive chain lengths, the multiplicities are

| Length | Minimum support | Number of shortest certificates |
|---|---|---|
| $3q$ | $5q+1$ | $2q+2$ |
| $3q+1$ | $5q+3$ | $(q+1)(2q+5)$ |
| $3q+2$ | $5q+4$ | $1$ |

Thus $s_{6k}-\lceil p_{6k}\rceil=k$. For example, at length 60 there are 182 rows and 42 shortest certificates. Each uses 101 rows, while the fractional packing has value 91.

## System and normalization

Use distinct row labels $A_j,B_j$ for $0\le j\le m$ and $E_j$ for $0\le j<m$. Write $P_j=(A_j,B_j)$. In the two columns belonging to block $j$, the five rows in cyclic order

$$
(A_j,B_j,A_{j+1},B_{j+1},E_j)
$$

have respective vectors

$$
(1,0),\quad(1,2),\quad(-1,1),\quad(-1,-1),\quad(1,-2).
$$

Other entries in those columns vanish. Neighbouring blocks share the same two row labels in the same order. Contributions from both column pairs add in a shared row. Minimize $\rho\ge 0$ under $M_i x\le -1+\rho$ for every row $i$. The vector $x=0$ works at radius one. A certificate is a nonnegative vector $u$ with $M^\top u=0$ and $\sum_i u_i=1$. Taking the corresponding weighted sum gives the reverse bound $\rho\ge 1$.

For one block, write its five weights in order as $(a,b,c,d,e)$. The cancellation equations are equivalent to

$$
c=(a-b+3e)/2,\qquad d=(a+3b-e)/2.
$$

In particular, $c+d=a+b+e$. If either shared pair has sum zero, both sums and $e$ vanish by nonnegativity and the two equations. This propagates along the chain, contradicting normalization. Every pair therefore has positive sum.

## A local support bound

Let $z(x)$ be one for $x>0$ and zero otherwise. The potential $\phi(a,b)=1+z(a)+2z(b)$ satisfies

$$
5+\phi(a,b)\le 3\bigl(z(a)+z(b)+z(e)\bigr)+\phi(c,d).
$$

After cancellation this asks for $2z(a)+z(b)+3z(e)+z(c)+2z(d)\ge5$. When $e>0$, each of the two pairs contributes at least one. When $e=0$, the equations force $a>0$, $d>0$ and $b+c>0$, which suffice as well.

Sum the inequalities from left to right. Each step counts its left pair and the row $E_j$. The terminal pair is counted separately. The initial potential is at least two and the terminal potential is at most three times the support of the terminal pair. Consequently $3s_m\ge5m+2$.

## Constructing weights

Use the letters $A,B,C$ to prescribe positive multiples of $(1,0),(0,1),(1,1)$ on a shared pair. The following table gives $e$ for each transition when the left pair has scale one. For scale $t>0$ multiply that entry by $t$. A dash marks the impossible transition.

| From | To $A$ | To $B$ | To $C$ |
|---|---:|---:|---:|
| $A$ | 1 | — | 0 |
| $B$ | 3 | $1/3$ | 1 |
| $C$ | 4 | 0 | 1 |

Substitution gives a positive multiple of the target pair. Starting with scale one gives all the weights of a word. Divide by their total to normalize. These choices are sufficient for constructing the required supports. The table need not generate every feasible support. For $m=1$, $(3,1,1,3,0)/8$ satisfies both cancellation equations. Its two pairs each have both coordinates positive and its final weight is zero, whereas the table chooses a positive final weight on the $C$ to $C$ step.

For $m=3q+r$, start with $A$ and append $C,B,A$ exactly $q$ times. Append nothing, $A$, or $C,B$ according as $r=0,1,2$. The initial pair costs one positive row. Each triple of steps costs five new positive rows. The three possible endings add zero, two or three. This construction attains the lower bound and proves the optimal radius.

## Which deletions improve the radius?

A deletion $D$ improves the radius if some $\rho<1$ is feasible on the remaining rows. Scaling the surviving inequalities by $1/(1-\rho)$ reduces the test to $M_i x\le -1$ for $i\notin D$.

The inclusion-minimal improving deletions are exactly the following sets.

1. Each consecutive pair in the cyclic order of a pentagon, counting shared edges once.
2. Each triple $\{E_j,E_{j+1},E_{j+2}\}$ within the chain.

There are $4m+1$ distinct pairs and $\max(0,m-2)$ triples.

### Improvement witnesses

Number local positions from 0 to 4. For the edges $01,12,23,34,40$, respectively, choose the local two-coordinate vectors

$$
(3,2),\quad(-1,2),\quad(-1,0),\quad(-1,-2),\quad(3,-2).
$$

Each yields at most $-1$ on its three remaining local rows. For the consecutive triple use $(-1,-4),(2,-4),(5,-4)$ on the three blocks, in order. From left to right the four surviving pair contributions, with shared entries added, are $(-1,-9),(-1,-1),(-1,-1),(-9,-1)$.

Multiply the selected one-block or three-block patch by $8^m$. For each block $i$ strictly to its left use $8^i(-1,0)$. For each block $i$ strictly to its right use $8^{m-1-i}(3,2)$. On the side facing the patch, an exterior block contributes at most seven times its scale. The nearer block contributes at most minus eight times that scale on each surviving shared row. All other surviving rows already meet the bound. Any superset of such a deletion also improves the radius.

### Certificates on every remaining set

Suppose $D$ contains none of the displayed pairs or triples. The deleted $E_j$ form runs of length one or two. For each run, assign letters to the incident shared pairs as follows.

* A two-step run gets $A,C,B$. The first deleted $E$ forces $A_j$ and $B_{j+1}$ to survive. The next forces $A_{j+1}$ and $B_{j+2}$ to survive.
* A one-step run gets $A,C$ if $A_{j+1}$ survives. Otherwise it gets $C,B$. In the latter case $B_j$ must survive because it is adjacent to $A_{j+1}$.

Different runs use disjoint sets of pairs. At each unassigned pair use the letter with all surviving coordinates positive. Both rows cannot have been deleted. Every deleted $E$ now lies on a zero-weight transition.

For an undeleted $E_j$, a pair ending a run on its left has letter $B$ or $C$. A pair starting a run on its right has letter $A$ or $C$. A forbidden $A$ to $B$ step could therefore occur only between two unassigned pairs. It would require deletion of the adjacent pair $B_j,A_{j+1}$, which was excluded. The transition table gives a normalized certificate vanishing on $D$. Hence $D$ cannot improve the radius. The displayed deletions are incomparable by inclusion, so the characterization is exact.

## Packing and connectivity

A packing assigns nonnegative weights to improving deletions. The sum of weights using any row is at most one. Replacing any deletion by a minimal improving subset preserves feasibility and total weight. Each such subset has at least two rows, so twice the packed weight is at most $3m+2$.

The outer perimeter consists of $P_0,P_m$ as unordered pairs and the following edges for every block,

$$
\{B_j,A_{j+1}\},\quad\{A_j,E_j\},\quad\{B_{j+1},E_j\}.
$$

It is a Hamiltonian cycle. Starting with one pentagon, each extension replaces a single outer edge by the other four edges of the new pentagon, introducing three fresh vertices. Giving every perimeter edge weight $1/2$ saturates all rows and proves $p_m=(3m+2)/2$. Thus the graph of improving pairs is connected even when the rounding gap grows without bound.

## Counting shortest certificates

Let $S$ be a minimum support. Its complement cannot contain an improving deletion. The construction above therefore yields a table word supported in $S$. Minimality forces it to have exactly support $S$. Distinct words have distinct pair supports. Conversely every word gives a feasible normalized certificate.

Moreover, a minimum support determines its normalized vector uniquely. If $u\ne v$ have the same minimum support, the difference $u-v$ has zero total and some negative coordinate. Starting at $u$, move a positive distance along $u-v$ until the first positive coordinate vanishes. This preserves normalization and cancellation and strictly reduces the support, a contradiction. Hence counting shortest words is equivalent to counting shortest normalized certificates.

For a word ending in a prescribed letter, record the pair (minimum cost, number of words of that cost). On a tie add the counts. Let $\oplus$ mean this minimum-with-ties operation and $x+d$ add $d$ only to the cost. Initially the three entries $(X,Y,Z)$ for $A,B,C$ are $(1,1),(1,1),(2,1)$. Appending one letter gives

$$
X'=(X\oplus Y\oplus Z)+2,\qquad Y'=(Y+2)\oplus(Z+1),\qquad
Z'=(X+2)\oplus((Y\oplus Z)+3).
$$

Conditioning on the preceding letter in the table word proves this recurrence. For $m=3q+r$, subtract $5q$ from each cost and leave counts unchanged. The resulting entries are

| $r$ | $X$ | $Y$ | $Z$ |
|---|---|---|---|
| 0 | $(1,1)$ | $(1,2q+1)$ | $(2,(q+1)(2q+1))$ |
| 1 | $(3,2q+2)$ | $(3,(q+2)(2q+1))$ | $(3,1)$ |
| 2 | $(5,(q+1)(2q+5))$ | $(4,1)$ | $(5,2q+2)$ |

The first row at $q=0$ is the initial condition. The recurrence takes row zero to row one and row one to row two. From row two it gives row zero at $q+1$, restoring the additional five units of cost. This proves the table by induction. Taking $X\oplus Y\oplus Z$ gives precisely the stated $N_m$.

## Verification scope

In the Lean namespace `IntervalCertificates.Pentagons`, `exactMinimum` proves the exact minimum for the inductive chain of real nonnegative weights satisfying the two cancellation equations per block, with total weight one. The suffix counts the shared pair exactly once. The theorem `exactFractional` gives the fractional optimum of the explicit pair-and-triple hypergraph. The theorem `everySix` checks the rounding identity and `wordCounts` proves the closed form of the displayed cost and count recurrence.

The theorems `exactEnumeration` and `shortestCounts` in [Enumeration](../../lean/IntervalCertificates/Enumeration.lean) identify the compressed scores with the minimum and its multiplicity on recursively expanded lists of word costs.

The [proof map](../../CONTENTS.md) now includes the deletion characterization, a Hamiltonian tour, the full packing result and a support-preserving bijection. The [matrix theorem](../../lean/IntervalCertificates/LinearSystem.lean) states the count for normalized real dual points of minimum support, with minimality expressed by comparison with every other dual point. The [separate vector comparison](../shortest-vectors/) recovers all 31 shortest vectors for lengths one through six. No claim of mathematical priority or external peer review is made.

Run the exact arithmetic checks from this directory with Python 3.11 or later.

```sh
python3 -I -B check.py > observed.json
diff -u expected.json observed.json
```

The check compares integer Fourier–Motzkin elimination with the proposed deletion characterization on all 18,720 masks for $1\le m\le4$. It verifies explicit witnesses at ten chain lengths through 60. Two separate recurrences, one on table words and one on covers of the deletion hypergraph, check the counts through length 180. Eight deliberately invalid inputs must be rejected.
