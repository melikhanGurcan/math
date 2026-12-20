# What does a second batch buy?

On a fixed panel of 90 inputs the combined rule used 64 strict triple updates, compared with 74 for the active pair and 68 for the middle slope. On just **one input** it took fewer updates than both. A five-row example outside the panel shows why choosing the larger immediate increase can incur a later cost.

[Paper](../../preprints/clock-repair/) · [Exact solver](long-solve.py) · [Lean lemmas](../../lean/IntervalCertificates/ClockCombined.lean) · [Measurement plan](long-plan.md) · [Cases](long-cases.py) · [Timer](long-time.py) · [Raw data](long-readings.jsonl) · [Reader](long-summary.py) · [Summary](long-summary.json)

## One scan, three choices

Start with the [endpoint optimum](lp-study.md). At radius $r=p/q$ with $q>0$, multiply the common time and clock by $q$ and replace the intercepts by $qa_i-pw_i$ and $qb_i+pw_i$. Leave the slopes unchanged and multiply both clock bounds by $q$. This positive rescaling preserves all comparisons and their row indices. In particular it lets us keep integer intercepts on integer data. On success divide both witness coordinates by $q$.

The [ordered scan](../shared-centers/triples.py) either succeeds or returns an active pair and a first conflicting triple, with ties determined by the input order within each slope. In the first rule clear the ordered pair. In the second clear the whole middle slope of this triple. In the third solve both batches at the same radius and take the larger of the two thresholds. Stop on any permanent obstruction. Both thresholds are necessary. All inequalities have nonnegative rates, so the larger threshold clears both batches and neither can fail again. This bounds the number of combined updates by the number of interior slopes. The batch choices on a *different* run may change.

## Clearing a whole middle slope without forming all triples

Use increasing slopes $s_i<t=s_j<s_k$ and gaps $g=t-s_i$, $h=s_k-t$. For the upper test take the following affine forms in $r$.

$$
M_j=a_j-w_jr,\qquad A_i=-b_i-w_ir,\qquad B_k=-b_k-w_kr.
$$

For the lower test take $M_j=-b_j-w_jr$, $A_i=a_i-w_ir$, $B_k=a_k-w_kr$. In either case divide the comparison residual by $gh$ to get

$$
(M_j+A_i)/g+(M_j+B_k)/h.
$$

First maximize $M_j$, since both coefficients of it are positive. Maximize the two terms independently for this choice of $j$. This gives a largest normalized residual by three linear scans, including for coincident middle slopes. The implementation compares fractions by multiplication. If the maximum is positive, move to its zero or return a zero-rate obstruction. Repeat in the same orientation until all tests pass, then run the other orientation. Increasing the radius preserves all previously satisfied tests.

**A bound on positive selections.** Write $m,l,u$ for the positive numbers of middle, left and right rows. One orientation needs at most $m(l+u-1)$ positive selections, including any terminal obstruction. To see it, rank a form by the number of forms of strictly smaller speed in its family, where its value is height minus speed times radius. Use the middle family and the two families of divided terms for the chosen middle form. If the ranks are $j',i',k'$, use the integer

$$
j'(l+u-1)+i'+k'.
$$

It lies between zero and $m(l+u-1)-1$. A maximizer at a larger radius cannot have a larger speed, by adding the two optimality inequalities. If the middle speed drops, its rank drops, which pays for any reset of the other ranks. If it stays equal, the two middle forms agree everywhere. Thus each side speed can only fall or stay fixed. At least one falls, since otherwise the old and new sums agree everywhere, whereas the old sum is now nonpositive and the new one positive. The integer therefore strictly decreases. The estimate counts selections, excluding terminal nonpositive tests. It does not compare arithmetic complexity with the [pruning method](centres.py).

In Lean, `residual`, `select`, `indexBound`, `decrease` and `count` establish the algebra, order and counting steps for real forms. The translation of the Python loops to these hypotheses remains a written argument.

## A larger jump can cost an extra update

Here are the rows $(a,b,s,w)$ on $[-300,300]$ from an exploratory search after the timed panel.

| Row | a | b | s | w |
|---|---:|---:|---:|---:|
| 0 | −19 | 55 | 0 | 5 |
| 1 | 34 | 98 | 5 | 5 |
| 2 | −97 | −91 | 6 | 8 |
| 3 | 61 | 111 | 7 | 5 |
| 4 | −76 | −24 | 8 | 4 |

The pair and combined paths both take $277/26,237/22,984/91$. The middle-only path takes $604/75,984/91$. The smaller first increase keeps slopes 5 and 6 active together and next selects slope 6. The larger increase leads to slope 7 first. All three finish at clock $-80/7$ and time $-6649/91$. The lower comparison on indices $(0,2,3)$ is tight. This refutes a bound by the better individual run on the same input.

## Timings with exact output checks

The generator and plan were fixed locally before timing. No external timestamp was obtained. Python 3.12 with SciPy 1.17.0, one HiGHS thread, Linux x86-64. All 90 inputs gave accepted certificates from all four methods, including every warm run and timed repetition. We compare median process times within each input. The combined rule beat the pair on 46 inputs, the middle slope on 32, and both on 23. It used fewer updates than the pair on ten inputs and fewer than the middle slope on four. The sole strict improvement over both was distinct/512, zero-based replicate 3, with two updates versus three each.

In each cell below, counts out of five give wins over the [LP proposal with exact recovery](lp-time.py) in the order pair / middle / combined. There were no ties with the LP.

| Family | 256 rows | 512 | 1024 |
|---|---|---|---|
| Distinct slopes | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| Clustered slopes | 5 / 5 / 5 | 5 / 5 / 5 | 4 / 5 / 4 |
| Shared solution | 4 / 3 / 4 | 0 / 0 / 0 | 0 / 0 / 0 |
| Boundary | 5 / 5 / 5 | 5 / 4 / 5 | 5 / 5 / 5 |
| Fixed obstruction | 5 / 5 / 5 | 5 / 5 / 5 | 5 / 5 / 5 |
| Heterogeneous rates | 0 / 0 / 0 | 0 / 0 / 0 | 1 / 1 / 1 |

**The distinction that matters.** On 49 inputs no triple update occurred. Timing differences among the three exact rules there reflect variation in measuring essentially the same path. Restricting attention after the fact to the other 41 inputs, the combined rule was faster than both individual rules on six and faster than the LP on twelve. The overall 49 wins over the LP are sensitive to the panel composition. There is no general speed claim.

Run `python3 -IB long-summary.py` here to check all 1,800 stored answers and recompute the summary. Add `--fresh` to regenerate all exact paths, check the five-row counterexample, compare 600 small rational instances with independent clock elimination and verify both separation families at eight sizes. For new timings use `python3 -IB long-time.py` and keep the output separate. Timings vary by machine.
