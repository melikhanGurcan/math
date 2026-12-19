# When do coefficient changes preserve the supports of all certificates?

In each block $i$ of the [connected chain](../connected-pentagons/README.md), replace the fifth vector $(1,-2)$ by $(1,-\tau_i)$ with an arbitrary real coefficient. Keep the other four vectors and the shared row labels fixed. A certificate is a nonnegative vector with total mass one that cancels every column. Its support records the labels carrying strictly positive mass.

## A finite partition for real coefficients

**Claim.** For a fixed length $m\ge 1$, the family of all feasible supports is constant on each product of the following cells.

| Position | Cells for $\tau_i$ |
|---|---|
| Every block before the last | $(-\infty,-1),\{-1\},(-1,0),\{0\},(0,1),\{1\},(1,\infty)$ |
| Last block | $(-\infty,-1),\{-1\},(-1,1),\{1\},(1,\infty)$ |

These partitions are the coarsest ones valid independently at each position for every setting of the other coefficients. Some different products may still give the same family. The result includes empty families when cancellation is impossible.

In particular, the original supports are preserved precisely when every $\tau_i>1$. This includes supports larger than an inclusion-minimal one. On this region the [size distribution](../support-distribution/README.md) of inclusion-minimal supports transfers unchanged. The weights themselves can change.

### Proof by propagation of pair ratios

In one block write
$$
(a,b,c,d,e)=(u_{A_i},u_{B_i},u_{A_{i+1}},u_{B_{i+1}},u_{E_i}),
\qquad p=a+b,\quad q=c+d.
$$
The equations are $q=p+e$ and $d-c=2b-\tau_i e$. For a positive incoming mass set $x=b/p$. For a positive outgoing mass set $y=d/q$. Put $g=(1-\tau_i)/2$. When $p>0$,
$$
y=\frac{p h+e g}{p+e},\qquad h=x+\tfrac12.
$$

Record an absent pair by a separate state. For a positive pair record only the cell of its ratio in
$$
\{0\},\quad(0,1/2),\quad\{1/2\},\quad(1/2,1),\quad\{1\}.
$$
The state determines which coordinates are positive. To classify $g$ and $h$ also allow the two open tails outside $[0,1]$. The cell of $h$ is determined by the state of $x$.

1. When $p=0$ and $e=0$, the next pair is absent. When $p=0$ and $e>0$, the next ratio is $g$, provided it lies in $[0,1]$.
2. When $p>0$ and $e=0$, the next ratio is $h$, again restricted to $[0,1]$.
3. When $p>0$ and $e>0$, the ratio runs over the open interval between $g$ and $h$ if they differ, or their common value otherwise. Indeed $e/(p+e)$ ranges over $(0,1)$ for every fixed $p>0$. If both endpoints occupy one cell, only that cell intersects the attainable set before restricting to $[0,1]$. If their cells differ, all intervening cells are attained. Each endpoint cell is also attained exactly when it is open. Finally discard the tails.

Thus every allowed transition is realizable from **each** incoming pair in its state. Starting with an arbitrary pair in the initial state, lift a path one step at a time. Discard the all-zero path and divide by the total mass. This yields every support described by the paths. Conversely every certificate supplies such a path. This proves the seven-cell partition without imposing any bound on the length.

In the last block only the positive coordinates of the output matter. For $-1<\tau_i<1$ we have $0<g<1$. With $e>0$ the output can always have two positive coordinates, by taking $e$ large enough. The output $y=0$ is impossible, and $y=1$ is possible exactly when $p>0$ and $h>1$. With $e=0$ the coefficient has no effect. This proves the last-block merger.

### Distinguishing the cells

Fix all other coefficients at two. Any positive pair can be continued through the suffix by choosing $e>0$ to achieve $y=1/4$, since $h\ge 1/2$ and $g=-1/2$ there.

* Set all pairs and extra weights before the chosen block to zero, including its incoming pair. With $e>0$, an output is possible exactly for $-1\le\tau_i\le 1$. At $-1$ only its second coordinate is positive. At $1$ only its first coordinate is positive. In between both are positive.
* To separate the two exterior intervals, use the support with every $A_j$ and every $E_i$ positive and every $B_j$ zero. Each block then satisfies $(\tau_i-1)e=a>0$. Conversely these equations and $c=a+e$ construct the support from any $a_0>0$ when all $\tau_i>1$. This also proves necessity for preserving every original support.
* At a nonterminal position with $-1<\tau_i<1$, take the absent incoming pair and $e>0$ again. Require $E_{i+1}$ to have weight zero. The following output ratio must be $1-\tau_i/2$. This is impossible for $\tau_i<0$, equals one for $\tau_i=0$, and gives two positive coordinates for $\tau_i>0$.

These tests distinguish every pair of cells listed for the chosen position. They also distinguish the families of inclusion-minimal supports. Indeed any feasible support is a union of minimal ones. Starting with its nonnegative cancellation, choose a minimal support inside it and subtract a positive multiple of a cancellation on that support until a coordinate vanishes. Repeat with the residual until it is zero. Conversely a sum of nonnegative cancellations has the union of their supports and can be normalized.

## The single-block classification

Here $A,B,C,D,E$ abbreviate the **row labels** $A_0,B_0,A_1,B_1,E_0$. The table gives the entire list of inclusion-minimal supports.

| Coefficient | Supports |
|---|---|
| $\tau<-1$ | ABD, ACD, ADE |
| $\tau=-1$ | ABD, ACD, DE |
| $-1<\tau<1$ | ABD, ACD, BDE, CDE |
| $\tau=1$ | ABD, ACD, BDE, CE |
| $\tau>1$ | ABD, ACD, ACE, BCE, BDE |

For a direct derivation, a minimal support has at most three rows. Otherwise the two balance equations and normalization admit a nonzero homogeneous direction there. Moving to the first zero would reduce the support. There is no zero row. The only opposite pairs are DE at $-1$ and CE at $1$. For triples use
$$
2c=a-b+(1+\tau)e,\qquad 2d=a+3b+(1-\tau)e.
$$
With $e=0$ the two possibilities are ABD and ACD. With $e>0$ set it to one before normalization. A triple containing E uses two of the four pair coordinates. A positive input and zero output is impossible. A zero input gives CDE precisely for $-1<\tau<1$. With one input and one output, $d=0$ requires $a+3b=\tau-1$ and gives ACE or BCE. For $c=0$ we need $b-a=1+\tau$, giving ADE below $-1$ and BDE above $-1$. None of these triples contains a feasible pair in its stated range.

## Reproducible checks

Run from this directory with Python 3.11 or later. Only the standard library is used.

~~~sh
python3 -IB check.py > observed.json
diff -u expected.json observed.json
python3 -IBO check.py > optimized.json
diff -u expected.json optimized.json
~~~

The [program](check.py) obtains primitive integer rays directly from the balance equations with denominators cleared. Begin with the coordinate axes of the nonnegative orthant. At each new homogeneous equation keep zero evaluations and form cancelling combinations of generators of opposite signs. This spans the intersection as a cone. For any feasible combination, the positive and negative evaluations have equal total mass and can be matched in pairs. Nonnegative sums take unions of supports, so the inclusion-minimal candidate supports are exactly the minimal supports of the intersection. Two independent generators on such a support would allow subtraction to the first zero, contradicting minimality. Removing larger supports preserves generation by the subtraction argument above. No ratio states or distribution formula enter this search.

For lengths one through three the program visits every tuple of the seven cells with two assignments of rational representatives per tuple. Singleton cells necessarily repeat. It checks equality of the entire minimal-support sets and independently compares their union closures to the pair-ratio paths. The 798 evaluations include 5,354 minimal rays and 29,016 feasible supports counted across evaluations. The check also compares the terminal cells for every prefix and distinguishes cells with all other coefficients set to two.

For lengths one through seven, 1,142 original minimal supports agree exactly with those for a heterogeneous chain whose first coefficient is $1+10^{-18}$. The program checks the previous size formula, moves each individual coefficient to one in 28 tests, and rejects five malformed examples. At length seven all 636 primitive vectors change while their supports remain the same. The [reference output](expected.json) records the parameters and counts. Bit positions are $A_0,B_0,A_1,B_1,\ldots,A_m,B_m,E_0,\ldots,E_{m-1}$ from least significant to most significant. The two-block zero-boundary examples therefore give masks 108 and 124.

A [Lean proof](../../lean/IntervalCertificates/SharpCells.lean) now accompanies the written partition argument. The finite exact computations provide regression checks.
