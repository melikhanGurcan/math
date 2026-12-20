# Sensitivity to two changes of annotation time

20 December 2026. This exploratory plan was recorded locally before the
two-change calculation. There is no external timestamp. The earlier
one-change results and lengths and cell counts of the frozen series were
already known. No new recording or acquisition pass is planned here.

Keep ES2011a and the earlier six meetings separate, both lag quotas, the
same score and lookup convention, X handling, and no exchanges. At cuts
$0\le t\le u\le N$ pick three offsets $x,y,z$ for the prefix of length
$t$, the following $u-t$ positions and the remaining positions. Require
$u-t\ge M$ and $|x-y|+|y-z|\le B$. The end pieces may be empty, and
offsets may repeat. Dwell is measured in retained seconds, independently
of class membership. It is a lower bound on the middle piece only.
Report any undefined assignments. Minimize the defined contrast. At equal
contrast prefer the earliest $t$, latest $u$, then lexicographically
first triple of cell indices. Do not apply the old gap tie rule.

Use dwell bounds 1, 60 and 300. For the entire real offset interval
from −500 through 500 ms examine zero, the right limit at zero, 80 ms,
the right limit at 80 ms and 100 ms. Separately, restrict all offsets to
the eleven points −500, −400, …, 500 ms and examine budgets of 1000 and
2000 ms. Compare with the single-change optimum on the same domain and
at the same budget. Report strict improvements, sign changes, dwell
effects and the contrast and witness for each series. Keep the two
domains separate. A result for eleven points cannot certify all offsets.

Test on synthetic data first. Check the cell feasibility arithmetic,
repeated and adjacent cells, strict thresholds, potentially undefined
means and a sign reversal example if found. Compare a reduced exact
calculation with direct enumeration on small instances, check winners
from frozen records by reconstructing their labels, and compare the
continuous single-change reference against the prior bounded profiles.
The fast reproduction may use a subset of settings provided the complete
calculation and its output remain separately available. No estimate of
population or field performance will be made.

Clarification before the recorded-series calculation. These eleven
uniformly spaced points are a fresh restriction of the continuous
interval. An earlier draft called them original points. The historical
eleven-point grid extended to two seconds and had uneven spacing.
The spacing, range, budgets and comparisons here remain unchanged.
