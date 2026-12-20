# Weighted repair of a common clock

See [the article](../../preprints/clock-repair/) for the notation. These examples are synthetic. Python 3.11+ and the standard library suffice.

~~~sh
python3 -IB check.py > short.out
cmp short.out expected.json
python3 -IB check.py --full > long.out
cmp long.out full.json
~~~

Pass a list or tuple of rows. Each row must be a list or tuple and the deletion budget must be a nonnegative integer. One-shot iterators are rejected so verification can read the same observations twice. A row is a four-tuple of lower intercept, upper intercept, slope and nonnegative expansion rate. The lower end falls by the rate times the common expansion, while the upper end rises by the same amount. Use integers or fractions.Fraction. An inverted input interval is a deliberate test of conflicting inequalities. Indices start at zero. The illustration uses units four times those of the paper.

~~~python
from check import solve, verify, deletion
rows = [(-1, 1, 0, 1), (2, 4, 1, 1), (-1, 1, 2, 1)]
cert = solve(rows, -4, 4)
verify(rows, -4, 4, cert)
print(cert)
print(deletion(rows, -4, 4, 1))
~~~

The certificate records the expansion, clock, common time and an attaining scalar comparison. The first three entries are None for a permanent obstruction. A positive radius uses an ordered pair or a slope-ordered triple. The reader checks one comparison and the supplied primal data, without searching for a maximum. The separate elimination procedure combines upper and lower clock bounds directly and never calls the comparison routine.

Both runs take every multiset of zero through three rows from 24 choices. Centres are −2 or 2, slopes are −1, 0 or 1, radii and expansion rates are 0 or 1. The two clock ranges are [−2, 2] and [1, 1]. The extended run increases the seeded general tests from 128 to 4,096 and the deletion questions from 32 to 512. Deletion tests compare the branch optimum and its retained witness with exhaustive choice of removed rows for budgets of one and two. Ties can return different optimal row sets. Deleting a constraint cannot spoil an existing fit, so testing exactly the deletion budget suffices for the reference. Each deletion removes both bounds of an observation.

The 5,850 shared grid cases and seeded prefixes are repeated across runs. Do not add the two runs together. The certificate counts report the first attaining comparison in the enumeration. They do not measure the minimum number of observations among all certificates.
