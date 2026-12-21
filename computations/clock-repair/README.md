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

## Adaptive batches

[The extended article](../../preprints/clock-repair/paper.pdf) gives the algorithm and an example with many successive radii. [pivot.py](pivot.py) uses the [fixed-radius scan](../shared-centers/triples.py). Run from this directory in a trusted copy of the complete repository. The reader in [check.py](check.py) accepts the same certificate format for both methods.

~~~sh
python3 -IB batches.py | diff -u batches.json -
python3 -IB batches.py --full | diff -u batches-full.json -
python3 -IB compare.py | diff -u compare.json -
python3 -IB measure.py > fresh.jsonl
~~~

The first two commands compare the full list, the batch solver and a separate elimination. The trace reader rebuilds all candidate clock bounds directly, checks that no former pivot returns at a later failure, verifies the secant inequalities and checks the largest ratio in each completed batch. A permanent obstruction can stop the inspection before the end of a batch. Six altered traces must fail. The short run uses a subset of the grid and a prefix of the same random cases. The full run repeats the 9,946 cases of Section 5 and adds twelve cases with deliberately many pivots. These two runs overlap.

For a hand check, use the following with Python in this directory.

~~~python
from batches import staircase, solve, base
rows, lo, hi = staircase(4)
trace = []
answer = solve(rows, lo, hi, trace)
base["verify"](rows, lo, hi, answer)
print(answer)
for pair, count, old, new, key in trace:
    print(pair, count, old, new, key)
~~~

The four jumps reach 1, 2, 3 and 4. The last radius works at clock zero and time zero. Each trace entry identifies its pivot (empty for an endpoint batch), comparisons examined, old and new radii and the supporting comparison.

[The timing plan](plan.md) describes the 60 inputs and order of measurement. [compare.py](compare.py) reproduces the summary from [archived readings](readings.jsonl), regenerates the cases and checks certificates, radii and work counts. Times are process CPU nanoseconds. Counted tests are scalar pair and triple comparisons outside the fixed-radius scans. A fresh invocation of [measure.py](measure.py) repeats both timed algorithms with certificate checks and will have different times. The recorded execution used Python on Linux. The deterministic summary does not rerun the timer. Do not replace the original readings with a new run when verifying the published table.

## Group all triples with one middle slope

[centres.py](centres.py) implements Sections 10–12 of the [article](../../preprints/clock-repair/). Its reader is still `verify` in [check.py](check.py). To check the exact computations, run

~~~sh
python3 -IB centre_tests.py | diff -u centres.json -
python3 -IB centre_tests.py --full | diff -u centres-full.json -
~~~

For a short trace with a repeated slope, run the following code from this directory.

~~~python
from centres import solve, base

rows = [(0, 0, 0, 0), (2, 4, 1, 4), (1, 3, 1, 1), (0, 0, 2, 0)]
trace = []
answer = solve(rows, -4, 4, trace)
base["verify"](rows, -4, 4, answer)
print(answer)
print(trace)
~~~

Both middle rows have slope one. The earlier pivot rule raises the radius to 1/2 and then to 1. Grouping the middle rows reaches 1 in one jump. The earliest clock and common time are both zero. Each trace record gives the middle slope, old and new radii, and attaining comparison. A missing slope denotes the initial endpoint batch. A missing new radius certifies permanent incompatibility.

For one orientation each side supplies lines of the form $h-vr$. The solver pairs lines within each side, selects a median of the crossings and prunes dominated lines. The [checker](centre_tests.py) verifies the complete strict failure set before and after each pass in its audit sample by considering every left–right pair. It separately checks median selection with repetitions and ties up to 513 inputs. In the full run, 6,261 passes removed 9,882 lines. The solver needs no audit hook for normal use.

The extended check reuses the 9,946 cases from the full scalar comparison, with 600 further rational examples involving repeated slopes. Each trace is checked by enumerating the original scalar comparison groups. The minimum is compared with direct elimination. The returned clock and common time are also compared with the scalar and pivot solvers. The two runs overlap. Do not sum their counts.

| Cases | Fewer failed groups than failed pivots | Same number | More failed groups |
|---|---:|---:|---:|
| 9,946 reused | 37 | 9,885 | 24 |
| 600 additional | 157 | 427 | 16 |

Twelve staircase tests use one to 64 moving rows. Each ends at the predicted radius, with as many failed groups as moving rows. The 64-step case is an example of the general tight bound in [ClockCentreSharp](../../lean/IntervalCertificates/ClockCentreSharp.lean). Six deliberately corrupted traces must be rejected. The checker enumerates many comparisons that the grouped solver avoids. Its run time does not measure the speed of the solver.

For the separate numerical comparison and a faster endpoint implementation see [LP study](lp-study.md).

## When a larger jump misses a useful slope

[Sections 12–16](../../preprints/clock-repair/paper.pdf) compare the pivot, the middle-slope group and their union. [separation.py](separation.py) reconstructs the three paths from a complete list of scalar thresholds. It enumerates every strictly ordered pair to find the clock at each failure and rejects tied maximizers on these examples. A failing left comparison selects the first pivot row's slope in preference to the second. The union takes the larger of the two batch thresholds, with both evaluated at the same pivot. These finite checks require a positive finite optimum and no initial endpoint jump.

~~~sh
python3 -IB separation.py | diff -u separation.json -
python3 -IB separation.py --full | diff -u separation-full.json -
~~~

The [short](separation.json) and [full](separation-full.json) runs overlap. The full check covers 41 systems and 123 routes. For each system it also replays the pivot and group implementations and compares their certificates with the scalar optimum. An independent clock elimination checks all 23 systems with parameter at most eight or in the separate five-row example.

| At parameter 64 | Pivot | Group | Combined |
|---|---:|---:|---:|
| One interior slope | 64 | 1 | 1 |
| Reflected staircase | 2 | 64 | 2 |
| Skipped slope | 63 | 2 | 63 |

In the last family a group jump to radius one reveals a repeated slope that forces the optimum. Jumping instead to $7/3$ bypasses that opportunity. The [formal count theorem](../../lean/IntervalCertificates/ClockSplitSkipCounts.lean) applies for every integer parameter at least three. The five-row example gives counts 3, 2 and 3 even with distinct slopes. These comparisons count failed batches only.

[Combined steps and the longer panel](long-study.md) compares measured costs on a separate set of inputs.

## Two shortcuts and a capped race

[Sections 17–21](../../preprints/clock-repair/paper.pdf) give a family where each separate path needs only three updates, while the larger-jump rule needs $m-2$. [ClockRouteCounts](../../lean/IntervalCertificates/ClockRouteCounts.lean) proves these exact counts for every $m\ge6$. The pair pivots in the trace are unique.

~~~sh
python3 -IB routes.py > trial.json
cmp trial.json routes.json
python3 -IB routes.py --full > trial-full.json
cmp trial-full.json routes-full.json
~~~

The [short check](routes.json) covers five family parameters and the ten-row example. The [extended check](routes-full.json) covers 16 parameters from 6 through 64 and the same ten-row example. The sets overlap. For every route the program compares the solver trace with a direct search through increasing pairs and the two scalar comparison lists. It verifies the final certificate, and for parameters up through 12 also compares the radius with a separate elimination. It recomputes all ten one-row deletions in original row order. None retains the strict loss. This is a local deletion check. Eight deliberately modified traces or certificates must be rejected.

Each fixed-radius scan, including the final successful one, is charged one slot per strictly increasing pair and two slots per input row. The subsequent pivot batch pays once per exterior comparison. The slope batch pays once per ordered triple and orientation at that middle slope. The union pays both lists in full. The common endpoint stage lies outside this charge model. The program replays the recorded lists without making future jumps available to either lane. Charges have no timing units.

Whole-batch alternation starts with a scan on each path and checks the next scan immediately after each jump. Unit-slot alternation reserves odd turns for the pivot path and even turns for the group path. A lane at its update limit can still finish via its current scan. If that scan fails, the remaining slots for that lane idle. A successful scan or the global deadline ends the replay. The program checks 16 cap and deadline combinations per input against the [abstract arrival criterion](../../lean/IntervalCertificates/ClockRouteBudget.lean), including zero budget and one unit below the faster separate cost. The displayed unit-slot run uses a cap of three updates per path and the smaller separate bill as its work allowance per path. At $m=64$ it uses 21,287 slots and six updates in total. At $m=6$ its 871 slots exceed the combined rule's 774. These counts depend on the charge model. Section 21 studies a different implementation using linear scans.

## Distinct slopes and stable losses

[Sections 22–26](../../preprints/clock-repair/paper.pdf) give a family with no repeated slope, a separate seven-row box and a constraint on four-update losses. Run the commands here with Python 3 and the standard library.

~~~sh
python3 -IB unique.py | diff -u unique.json -
python3 -IB unique.py --full | diff -u unique-full.json -
python3 -IB unique_box.py | diff -u unique_box.json -
~~~

[Short results](unique.json) include the parameters 6, 8 and 12. [Full results](unique-full.json) cover 12 parameters from 6 through 64. Both include a second example with positive rates. Both repeat the older experiment of splitting each duplicated slope in Section 19. The short run uses scale 8 and the full run uses eight powers of two from 8 through 1,024. Every one of the 1,152 full perturbations gave 3, 3 and 3 updates. The panels overlap.

[The checker](unique.py) verifies that the endpoint batch passes at zero, reconstructs each failure from all strictly increasing pairs and requires a unique maximizing pair. It checks the priority of left failures, both scalar lists as applicable, every reported jump and its attaining comparison. It then checks the final scan and the solver's exact certificate. Up to 19 rows it also checks the optimum by a separate elimination. The two detailed cases include every attaining label with a positive denominator, including ties. Ten negative controls cover shortened, extended and corrupted traces, a repeated slope, an insufficient clock box and a tied maximum. Row indices are zero-based.

The [box check](unique_box.py) replays the central seven rows, then uses integer endpoints for the full 28-dimensional box of radius $1/100$. The [interval results](unique_box.json) cover 1,071 scalar and 160 pivot comparisons. The intervals preserve the strict order of slopes. All denominators are positive. Every label is compared to each visited label except itself. Comparing a label to itself always gives equality. At every failure the winning pair remains strictly above all competitors and inside the clock bounds. The attained labels and resulting counts are constant, although the radii vary. The same interval test is inconclusive at $1/80$. It supplies no counterexample there.

### Reading the work estimates

The fields in each three-element array follow the order pair, group, union. The calculation uses unreduced integer ratios. It counts operations on signed magnitudes with zero assigned one bit. Additions, subtractions and comparisons cost one plus the larger width. Products cost the product of the widths. The model omits indexing, list construction, sign changes, bookkeeping and external verification. Each run checks every exterior comparison, reuses that list for the pivot threshold when requested and computes the middle group separately. It counts overlap on both lists.

| Field | Meaning |
|---|---|
| `updates` | Failed scans only |
| `insertion_sort` | Extra comparison cost on the tabulated order, omitted when supplied in slope order |
| `endpoints` | Shared startup checking every ordered pair at zero, also checked on presorted input |
| `final_scans` | Successful scans alone |
| `work` | All failed scans, batches and final scans, excluding startup |
| `turns_64` | First finish when each lane takes at most 64 charge units per turn, pair lane first |

The turn calculation assumes a charge can be paused and resumed without overhead. It gives a count in the stated model. Timings of the optimized solver cannot be inferred from these bills. The [Lean witness](../../lean/IntervalCertificates/ClockUniqueCounts.lean) covers the 13-row integer example at $m=6$. The interval program, the family for general $m$ and the cost argument have separate evidence.
