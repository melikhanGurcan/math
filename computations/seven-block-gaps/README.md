# Seven-block projections with a missing count

This calculation accompanies [Gaps in seven-block certificate supports](../../preprints/seven-block-gaps/). For every seven-block slope word with a gapped set of extra-row counts, the set has the form $\{1\}\cup\{3,\ldots,k\}$ with $3\le k\le 7$. A direct calculation with integer rays tests the effect of restricting to inclusion-minimal supports.

## Reproduce

From this directory with Python 3.11 or later, run either command. No third-party modules are required.

~~~sh
python3 -IB check.py
python3 -IB check.py --full
~~~

Both commands print the same [summary](expected.json). The ordinary check verifies the criterion for all 823,543 words, compares 343 prefix maxima and 343 triples of free slopes against integer rays, and tests one gapped example for each maximum. The extended command also computes all 6,256 gapped cases by integer rays and checks the full joint table stored as `JOINT` in [check.py](check.py). It writes its completion message to standard error. The repository-wide verification uses the ordinary command.

## Two-sided calculation

Digits 0 through 6 indicate the real cells cut by −1, 0, 1, including the three singleton cells. The rational representatives are −2, −1, −1/2, 0, 1/2, 1, 2. Six states represent absence and the five cells of the second weight's fraction in a positive pair. With no extra row, this fraction increases by 1/2. With an extra row, mix the increased fraction and half of one minus the slope with both coefficients positive. The code intersects this open segment with the five output cells, treating coincident endpoints separately. The [support-language reduction](../support-languages/) explains why the reachable cells depend only on the input cells.

Each bitset records attainable counts. Forward propagation over three letters starts with zero cost in every state. Backward propagation over four letters permits only positive terminal mass. For each shared state sum all pairs of attainable counts, then take the union over states. Compare the result with the inequalities and suffix cases in Section 4 of the paper. The presence of a gap is checked directly by testing whether adding the lowest set bit to a nonzero mask yields a power of two.

The five-cell convention at the last position keeps digits 0, 1, 3, 5, 6. It merges final digits 2, 3 and 4. The two totals count cell products, not equivalence classes of support families.

## Integer calculation

The [integer cone routine](../coefficient-stability/check.py) intersects the nonnegative orthant with the balance equations, retaining minimal supports. The extra indices are the last seven bits at length seven. Project each minimal mask and take nonempty unions. This procedure is valid because support union commutes with projection. If a nonempty minimal support projects to the empty set, retain the zero mask. The joint table compares the highest attainable counts before and after restricting to minimal supports. Rows and columns both run from 3 through 7. The extended test checks only words whose full projections have a gap. It does not classify all possible minimal projections on the remaining words.
