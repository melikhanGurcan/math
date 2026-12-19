# The size distribution of inclusion-minimal covers on a pentagon chain

How many distinct inclusion-minimal covers use exactly $s$ rows? A cover is inclusion-minimal when removing any of its rows breaks the covering property. A shortest cover has minimum size among all covers. The two notions coincide at some short lengths and diverge already at two blocks.

[Revised manuscript](../../preprints/connected-pentagons/paper.pdf) · [Representation by real certificates](../../lean/IntervalCertificates/Irreducible.lean) · [Formal counting result](../../lean/IntervalCertificates/Distribution.lean)

## Result

For $m\ge 0$ blocks put $n=m+1$. Let $a_{n,k}$ count inclusion-minimal covers with $s=2m+1-k$ rows. Set $a_{0,0}=1$ for an auxiliary empty word. Then

$$
\sum_{n,k\ge 0}a_{n,k}z^ny^k =
\frac{1}{(1-2z)(1-z^2)-yz^3}.
$$

The **complete range** of sizes is

$$
\left\lceil\frac{5m+2}{3}\right\rceil
\ \le s\le\ 2m+1 .
$$

For $0\le k\le\lfloor n/3\rfloor$ write $r=n-3k$. The multiplicity is

$$
a_{n,k}=\sum_{j=0}^{\lfloor r/2\rfloor}
  2^{r-2j}\binom{k+j}{k}\binom{k+r-2j}{k}.
$$

Every term in this range of $k$ has positive multiplicity. Outside it the multiplicity is zero.

| Blocks | Size and multiplicity, in increasing order of size | Total |
|---|---|---:|
| 1 | 3 × 5 | 5 |
| 2 | 4 × 1, 5 × 10 | 11 |
| 3 | 6 × 4, 7 × 21 | 25 |
| 4 | 8 × 14, 9 × 42 | 56 |
| 5 | 9 × 1, 10 × 40, 11 × 85 | 126 |
| 6 | 11 × 6, 12 × 107, 13 × 170 | 283 |

At $m=60$ there are 21 sizes from 101 through 121. There are 42 covers of size 101, out of 2,742,797,129,298,553,553,800 inclusion-minimal covers in total.

## The hypergraph

At positions $0,\ldots,m$ take the row pairs $(A_i,B_i)$. Block $i$ has the additional row $E_i$ for $0\le i<m$. The edges to be met are

- all consecutive pairs in the cyclic order $A_i,B_i,A_{i+1},B_{i+1},E_i$ of each block, with shared edges counted once,
- every triple $E_i,E_{i+1},E_{i+2}$ of consecutive extra rows.

Include the vertical pair at every position, including the single pair for $m=0$. The zero-block case is a combinatorial boundary convention.

For a cover $S$, record which rows of each vertical pair belong to it. Write **A** for the first alone, **B** for the second alone and **C** for both. The edge $\{B_i,A_{i+1}\}$ rules out **AB**. A word without **AB** is called legal. For a legal word define its footprint by taking the indicated pair rows and taking $E_i$ except at steps **AC** and **CB**. Every such footprint covers the hypergraph. An omitted $E_i$ has both $A_i$ and $B_{i+1}$ present, and a run of omitted extra rows has length at most two.

## Characterization by words

**Claim.** The inclusion-minimal covers are precisely the footprints of legal words in which each **C** is immediately preceded by **A** or immediately followed by **B**, possibly both. The word of such a cover is unique.

**Proof.** A chosen row is indispensable exactly when some edge meets the cover in that row alone. Call such an edge private for the row.

First let $S$ be an inclusion-minimal cover. If $E_i$ is absent, $A_i$ and $B_{i+1}$ must be present, giving **AC**, **CB** or **CC**, since **AB** is forbidden. In the **CC** case, $B_i$ has no private edge unless $i>0$ and $E_{i-1}$ is absent. Indeed its vertical and outgoing across edges each have their other row present. Likewise $A_{i+1}$ requires $i+1<m$ and $E_{i+1}$ absent. Three consecutive omissions are impossible. This excludes **CC**.

Conversely suppose $E_i$ is present at **AC**. Since both $A_{i+1}$ and $E_i$ are present, the only possible private edge for $B_{i+1}$ requires the next position $i+2$ to exist and have letter **B**. The missing row $B_i$ forces $E_{i-1}$ present whenever defined. The missing row $A_{i+2}$ forces $E_{i+2}$ present whenever defined. Thus every triple containing $E_i$ has another chosen row. Both pair edges through $E_i$ already have another chosen row as well. This contradicts indispensability of $E_i$. Reversal of the chain with interchange of **A** and **B** preserves all edges and proves the **CB** case. Consequently $S$ is its word's footprint.

If a **C** has neither the required predecessor nor the required successor, its $A_i$ row has no private edge. Its vertical edge contains $B_i$, its incoming across edge, if present, contains $B_{i-1}$, and the outgoing edge through $E_i$, if present, contains $E_i$. This proves necessity.

For sufficiency, the sole chosen row of any singleton pair has its vertical edge as a private edge. At a **C** preceded by **A**, the rows $B_{i-1}$ and $E_{i-1}$ are absent. The incoming across edge is private for $A_i$ and the edge through $E_{i-1}$ is private for $B_i$. A **C** followed by **B** is handled by reversal. For a chosen $E_i$, a left **B** or right **A** gives a private pair edge. The only remaining legal paid step is **CC**. The condition on the two letters forces **ACCB**. Both neighboring extra rows are then absent, so $E_i$ has a private triple. All chosen rows are indispensable. Reading the pairs recovers the word. This proves the claim.

## Counting the words

Let $c$ be the number of occurrences of **C** and let $k$ count occurrences of **ACB**. Each **C** accounts for one omitted extra row, with a second omission exactly when it is the centre of **ACB**. No omitted row is counted by two letters. The support size is therefore

$$
(n+c)+(m-c-k)=2m+1-k.
$$

Occurrences of **ACB** are disjoint. For every $0\le k\le \lfloor n/3\rfloor$, repeating **ACB** exactly $k$ times and appending $n-3k$ copies of **A** gives a qualifying word. This already proves the support range.

To count all words, mark each letter by $z$ and each completed **ACB** by $y$. The following automaton starts in $X$. A dash is a forbidden transition. The marked entry contributes one extra factor $y$.

| State | Meaning | Read A | Read B | Read C | May stop |
|---|---|---|---|---|---|
| $X$ | Initial or last letter B | $P$ | $X$ | $Q$ | Yes |
| $P$ | Last letter A | $P$ | — | $R$ | Yes |
| $R$ | Last two letters AC | $P$ | $yX$ | $Q$ | Yes |
| $Q$ | C still requiring a B | — | $X$ | — | No |

Using the state names for the generating functions of all admissible continuations gives

$$
\begin{aligned}
X&=1+z(P+X+Q), & P&=1+z(P+R),\\
R&=1+z(P+yX+Q), & Q&=zX.
\end{aligned}
$$

Eliminate $Q$ and substitute $R=X+z(y-1)X$ to obtain the displayed generating function $X$. Its coefficient of $y^k$ is

$$
\frac{z^{3k}}{(1-2z)^{k+1}(1-z^2)^{k+1}} .
$$

Expanding the two factors gives the stated finite sum. At $k=0$ it reduces to $\lfloor 2^{m+3}/3\rfloor$. At the other endpoint, writing $m=3q,3q+1,3q+2$ gives respectively $2q+2,(q+1)(2q+5),1$ shortest covers.

**Known specialization.** The unrefined series $X(z,1)=1/(1-2z-z^2+z^3)$ starts $1,2,5,11,25,56,126,\ldots$ and agrees with OEIS A106805, indexed by $n$, or A006054 at index $n+2$. See https://oeis.org/A106805. The second variable records the size deficit for the specified pair-and-triple system. No claim of priority is made for this interpretation or refinement.

## Relation to normalized certificates

In the chain model a nonnegative normalized cancellation meets every edge in the support, and every cover contains the support of such a cancellation. Under those two properties, minimal covers and inclusion-minimal supports coincide. Two different normalized vectors on the same inclusion-minimal support would give a nonzero difference with zero sum and at least one negative entry. Starting from the first vector and moving along the difference to the first zero coordinate gives another normalized cancellation with strictly smaller support. Thus each minimal support has exactly one normalized vector. These facts transfer the size counts to inclusion-minimal normalized certificates. No count of nonminimal vectors is implied.

## Exact checks

Run the following commands in this directory with Python 3.11 or later. Only the standard library is used.

~~~sh
python3 -IB distribution.py > observed.json
diff -u expected.json observed.json
python3 -IBO distribution.py > optimized.json
diff -u expected.json optimized.json
~~~

[The check](distribution.py) visits all 1,198,372 row masks for lengths zero through six and tests the private-edge criterion directly. It compares the resulting sets of row labels with an independent enumeration of all 3,279 candidate words. For each of 508 accepted words, it constructs integer weights up to a positive common factor, checks cancellation, and verifies full column rank of the balance and normalization equations restricted to that support by integer elimination. The checks force uniqueness after division by total mass.

The automaton and the coefficient formula agree at every size for $0\le m\le180$. The [reference output](expected.json) includes the full distribution at length 60. The generating-function calculation is a written proof. Finite checks serve as regression tests.
