# How many pieces when the pooled mean follows the class share?

[Sections 30–33 of the draft](../../preprints/timing-blocks/paper.pdf) · [Calculation](mean.py) · [Expected output](mean.json)

For a row $(n,m,v,w)$, put $N=n+m$ and $p=n/N$. Check the relation $(v+w)/N=\gamma+\beta p$ on every row. Keeping the same positions of one score sequence in the two classes guarantees the constant case. Merely keeping the same number of positions does not. For two or more distinct shares, two different shares determine the candidate line. Test the other rows, including ties, against it.

## Reproduce the calculation

Use Python 3.11 or later in this directory. The program needs only the standard library and uses integers and exact fractions. The numerical panels are synthetic. No audio is required.

~~~sh
python3 -IB mean.py > repeated-mean.json
cmp mean.json repeated-mean.json
python3 -IBO mean.py > repeated-mean.json
cmp mean.json repeated-mean.json
~~~

## The triple grid

Each row has share in $\{1/4,1/2,3/4\}$. Enumerate all ten nondecreasing triples, including repetitions. Assign each row a slack $e$ in $\{-1,0,1,4,9\}/64$ independently. For each triple use $\lambda\in\{-1,0,1\}$ and $(\beta,\gamma)$ in $\{(0,0),(-1,1/3),(1,-1/3)\}$. Put $\tau=\lambda+\beta$. Convert to integral rows with $N=192,384,576$ respectively using

$$
 v/N=e+(\gamma+\tau)p-\lambda p^2,\qquad w/N=\gamma+\beta p-v/N .
$$

These are unrestricted score sums. In particular some examples need scores outside the sign alphabet.

| Result | Triples |
|---|---:|
| One piece constructed | 4,896 |
| Two pieces constructed | 210 |
| No valid mixture bound | 6,144 |
| Total | 11,250 |

Among the 5,106 valid triples, 4,656 have repeated shares. Among the 6,144 invalid triples, 654 meet the target on each row separately. The grid counts parameter assignments, including assignments which produce equivalent normalized tests.

Two routes check feasibility.

1. For every pair of original rows, minimize the quadratic $mv-nw-\tau nm$ along the segment. Given coefficients $A,B,C$ and nonnegative endpoints, a negative interior value occurs exactly when $A>0$, $-2A<B<0$ and $B^2>4AC$.
2. Work in normalized shares. For $\lambda>0$ combine pair points by the maximum of row minima in Section 31. This uses at most a quadratic number of field operations and comparisons in the number of rows. It also covers a singleton intersection. For $\lambda=0$ use the constant centre. For $\lambda<0$ use alternating vertices on the lower hull, with the smallest ordinate at each tied abscissa.

Both routes agree on every triple. For each returned certificate the checker substitutes the affine centre back into the **original** rows and recovers the middle Bernstein coefficient from the two endpoint costs and the midpoint cost. It also checks that pieces meet exactly and cover the full ratio range. These counts record the constructed size. The grid alone cannot certify optimality.

## Sharpness and failed shortcuts

* With $\tau=1$, rows $(6,10,4,-4)$ and $(10,6,4,-4)$ force a cut at ratio one. The same line works on both sides, yet merging the pieces fails the Bernstein test. On the underlying sign record, adding all proper prefixes introduces an invalid mixture even though every single row passes.
* For each $K=2,\ldots,16$ the positive sign family in Section 31 has a two-piece certificate. For $\tau=0$ the program also checks one example with $\beta=-1$ and sixteen families with $\beta=1$. Their effective targets have opposite signs.
* For $\tau=-1$ and $K=1,\ldots,32$ the selected $K$ tight prefixes need exactly $\max(1,\lfloor K/2\rfloor)$ pieces. All $2(K+1)^2-1$ proper prefixes need exactly $\lfloor K/2\rfloor+1$. Over the 32 sequences this gives 25,024 proper prefixes. The program verifies the tight positions, the lower hull vertices and 653,138 row endpoint costs across both panels. With positive denominators cleared, the centre at each pivot is constant, so both endpoints suffice. In the five-row example of Section 32, using the unique tight row as the sole pivot fails.
* For example, with $K=8$ we have $N=162$ and tight lengths $18,36,\ldots,144$. The selected panel uses pivots $36,72,108,144$. Adding the endpoint lengths $1,161$ gives pivots $18,54,90,126,161$. A pivot of length $j$ means the constant centre $j/N$.

## Formal scope

| Claim | Lean module |
|---|---|
| Normalized cost, pair identity and singleton range | [PairedMeanCore](../../lean/IntervalCertificates/PairedMeanCore.lean) |
| Pair point, inner minimum and outer maximum | [PairedMeanWitness](../../lean/IntervalCertificates/PairedMeanWitness.lean) |
| Normalized validity and all original mixtures | [PairedMeanValidity](../../lean/IntervalCertificates/PairedMeanValidity.lean) |
| One or two pieces and a two-row obstruction | [PairedMeanPositive](../../lean/IntervalCertificates/PairedMeanPositive.lean) |
| Constant pieces on alternating shares | [PairedMeanNegative](../../lean/IntervalCertificates/PairedMeanNegative.lean) |
| Interior zero count and sharp bound when every slack vanishes | [PairedMeanSharp](../../lean/IntervalCertificates/PairedMeanSharp.lean) |
| Sufficient chord test and exact count with tight internal marks | [PairedMeanFrame](../../lean/IntervalCertificates/PairedMeanFrame.lean) |
| Block formula implies the full prefix count given tight boundary rows | [PairedMeanSigns](../../lean/IntervalCertificates/PairedMeanSigns.lean) |

The statements use real arithmetic. The rationality argument follows directly from the finite formulas. The sign counts, identification of the geometric hull and realization by concrete label rows use the written arguments in the draft. The Python code is checked by replay, separately from the formal results.
