# From a shortest word to an exact normalized vector

The test compares two finite sets of **vectors**, with rational coordinates. The first set comes from solving the cancellation equations on candidate supports. The second comes from lifting words and retaining those of minimum cost. The program checks equality coordinate by coordinate in both directions.

## Reproduce

Use Python 3.11 or later with the standard library. Run in this directory.

```sh
python3 -IB check.py > observed.json
diff -u expected.json observed.json
python3 -IBO check.py > optimized.json
diff -u expected.json optimized.json
```

The [program](check.py) reads no reference answers. The [expected output](expected.json) lists every shortest word, the elimination statistics and five deliberately rejected inputs. The comparison retains full exact coordinates in memory. The reported words specify how to regenerate them.

## Matrix search

For $m$ blocks order the coordinates as $A_0,\ldots,A_m,B_0,\ldots,B_m,E_0,\ldots,E_{m-1}$. In block $j$, write $(a,b,c,d,e)=(A_j,B_j,A_{j+1},B_{j+1},E_j)$. The two equations are

$$
a+b-c-d+e=0,\qquad 2b+c-d-2e=0.
$$

A certificate is nonnegative and has coordinate sum one. A support consists of the coordinates that are strictly positive.

The search uses increasing cardinality and tests every nonempty subset up to and including the first size with a certificate. Within each size, masks increase strictly and their number must equal the binomial coefficient. The search has no input specifying the minimum size, legal words, or forbidden deletions.

A restricted equation with just one sign among its nonzero coefficients rules out strictly positive weights on that support. All other supports go through integer Gaussian elimination. A trivial kernel is impossible for normalized weights. For a one-dimensional kernel, fix the free variable to one and solve exactly by rational back substitution. A positive ray determines one normalized certificate.

Kernels of dimension at least two cannot carry a **shortest** certificate with exactly the proposed support. Indeed, such a kernel contains a nonzero direction whose coordinates sum to zero. This direction has both signs. From any strictly positive normalized solution, move in this direction up to the first zero coordinate. That yields another normalized solution with smaller support. Hence discarding these cases is valid at the first feasible cardinality. It would be unsound for a search for every feasible vector at greater cardinalities.

## Word search

Letters $A,B,C$ encode directions $(1,0),(0,1),(1,1)$. Generate all words with $m+1$ letters without consecutive $AB$. Give the initial pair unit scale. For actual current weights $(a,b)$ and target direction $(c,d)$, solve the local equations for the next scale $t$ and the extra weight $e$.

$$
t=\frac{2a+4b}{c+3d},\qquad e=t(c+d)-a-b.
$$

Use $(tc,td)$ as the next pair. Normalize once after the last block. Each lifted vector must satisfy every matrix equation. The test checks the predicted support cost, uniqueness of its support among the generated words and recovery of its letters from positive pairs. Finally it compares all shortest lifts with the matrix search. Only after this comparison does it check the closed formulas.

| Blocks | Legal words | Minimum support | Shortest normalized vectors | Candidate supports | Gaussian reductions |
|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 3 | 5 | 25 | 9 |
| 2 | 21 | 4 | 1 | 162 | 13 |
| 3 | 55 | 6 | 4 | 1,485 | 69 |
| 4 | 144 | 8 | 14 | 12,910 | 341 |
| 5 | 377 | 9 | 1 | 89,845 | 654 |
| 6 | 987 | 11 | 6 | 784,625 | 3,349 |
| Total | 1,592 | | 31 | 889,052 | 4,435 |

## Limits and controls

For $m=1$ the normalized vector $(3,1,1,3,0)/8$ has support four. Its two positive pairs decode to $CC$, whose lift is $(1/6,1/4,1/6,1/4,1/6)$ with support five. No word gives the original support. The shortest support has size three. Thus the correspondence for minimum support cannot be extended to arbitrary supports.

For three blocks the program rejects a reversed shared pair in the last block, a doubled normalization, a missing middle block, and a permutation of weights. It also rejects the forbidden transition $AB$. These computations verify six finite instances. The same model conventions underlie both searches, so a shared error in the model would require a separate check.
