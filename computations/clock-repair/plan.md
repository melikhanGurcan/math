# Fixed comparison plan for weighted clock repair

Recorded locally on 20 December 2026 before the new timing measurements.
No external timestamp or independent registration is claimed. Cases are
synthetic. No time limit or effect size determines inclusion.

Compare the full scalar list from check.py with a solver that tests a
single tight pair and uses an entire batch of exterior comparisons at
each repair. Use Python's exact integers and fractions. Time both solvers
including the same certificate reader. Exclude input generation and
separate agreement checks. Use process CPU time, one untimed call of
each method per input and five timed calls per method, alternating
which method goes first across inputs and repetitions. For each input
use the median of the five times. Report medians by size and the
number of strict wins. Retain ties and losses. These are local
measurements, with no claim of general speed superiority.

With Python random.Random(181209), visit sizes 4, 8, 16, 32, 64 in
this order. For each size draw 12 cases. Number rows from zero. Draw
an integer centre from -32 through 32, a half-width from 0 through 5
and a rate from 1 through 5 in that order for every row. The slope is
the row index. Use clock bounds -16 and 16. Shuffle each completed
list with the same generator. For odd case indices add 80 to the centre
of the last row before shuffling. Retain every case. The full list
and the new solver must give the same expansion. Certificate ties are
permitted. The timing study concerns these two implementations only.

Test zero rates, repeated slopes, inverted intervals, point clocks and
permanent obstructions separately. Cross-check on small inputs by
independent elimination and by direct intersection of the original planes.
Use the certificate reader without calling either solver.
