# What changes when the reference is a linear program?

The clock, the common time and the radius are three real variables. A general solver can work with two inequalities per observation, without listing triples. Comparing against this reference changes the performance picture. The original batch program lost all 30 timed comparisons at 256 rows. A separate experiment eliminated the quadratic endpoint scan on many inputs. Even with this modification, results depend heavily on the family.

## The numerical proposal and the exact answer

For row $(a,b,s,w)$ submit the following constraints to the [HiGHS dual simplex interface](https://docs.scipy.org/doc/scipy/reference/optimize.linprog-highs-ds.html) of SciPy. Minimize $r$ with $L\le x\le U$, unrestricted $y$ and $r\ge0$.

$$
sx-y-wr\le -a,\qquad -sx+y-wr\le b.
$$

The numerical solver proposes observations via the support of its inequality marginals. With at most three such observations we compute a lower bound using the original rational coefficients. For the clock coordinate, try a rational approximation of the numerical value with denominator at most one million. For positive radius a tight comparison determines a candidate common time. At zero use the largest lower endpoint. For a report of status 2, try the zero-weight subsystem with artificial unit rates. Use the suggested observations to look for a permanent obstruction in the original system. No status code is a proof.

The [common reader](check.py) checks a single lower bound and every primal inequality exactly, or checks a strictly violated comparison with zero rate. It can reject the proposal. The LP route is a partial certificate generator. It has no completeness claim and never calls the batch optimizer. Different valid minimizing clocks are allowed.

## First experiment

[Plan](lp-plan.md) · [Inputs](lp-cases.py) · [Timing code](lp-time.py) · [Raw readings](lp-readings.jsonl) · [Reader](lp-summary.py) · [Results](lp-summary.json)

Each entry below is the number of inputs on which the batch solver had a lower median process time, out of six. There were no ties. Every input had a certificate on both sides, including 24 permanent obstructions and 24 zero optima. There were 72 positive finite optima. The sum of the batch wins was 36 out of 120. This fraction describes the chosen mix only.

| Family | 8 rows | 32 | 128 | 256 |
|---|---:|---:|---:|---:|
| Distinct slopes | 5 | 0 | 0 | 0 |
| Mixed slopes and rates | 6 | 0 | 0 | 0 |
| Already aligned | 6 | 6 | 1 | 0 |
| Boundary | 6 | 0 | 0 | 0 |
| Fixed obstruction | 6 | 0 | 0 | 0 |

The ten additional stress examples are from the staircase construction in the [paper](../../preprints/clock-repair/). The batch solver certified all ten. The LP route certified the eight through 32 increases. At 48 and 64 the input scaling is extreme and the interface returned status 2 without an accepted witness. The true optima are 48 and 64. These cases are outside the timing panel and are counted as missing certificates. We did not test independent numerical scaling strategies.

## Avoiding the full endpoint scan

[Algorithm](fast-edges.py) · [Lean statements](../../lean/IntervalCertificates/ClockEdgePrefix.lean)

Let $A_i(x)=a_i-w_i r+s_i x$ and $B_j(x)=b_j+w_j r+s_j x$ at the current radius. The residual for an ordered pair is the minimum of $A_i(x)-B_j(x)$ on the clock interval. Visit rows in nondecreasing slope order. At row $j$ the maximum residual involving the new row and an earlier or equal position is the larger of

$$
\max_{i\preceq j} A_i(U)-B_j(U),\qquad
A_j(L)-\min_{i\preceq j} B_i(L).
$$

Indeed $s_i\le s_j$ gives the right endpoint for the first orientation and the left for the second. When slopes coincide the residual is constant. The prefix includes the new row, so inverted individual windows are covered. Two running extrema and their indices suffice. With no rows there is no positive residual. The theorem `Prefix.sweep` proves the bound test given the prefix extrema.

If the largest residual $d-tr$ is positive and $t=0$, the comparison is a permanent obstruction. Otherwise jump to $d/t$. This is a necessary radius by the very same comparison. Every still positive residual $e-uv$ at any $v\ge d/t$ has $u<t$. In fact $e-ur\le d-tr$ by maximality. If $u\ge t$, subtracting $u(v-r)$ on the left and $t(v-r)$ on the right preserves the inequality, forcing $e-uv\le0$. See `advance` and `slower`. No fixed tie rule is needed.

The uncapped procedure needs at most as many positive updates as distinct positive pair rates. The implementation caps updates at $n$, the number of observations, and checks once more. If necessary it finishes by scanning all pairs. The cap is a work safeguard. For the two rows $(18,0,0,3)$ and $(11,1,0,1)$ with $[L,U]=[0,1]$, the first two radii are $3$ and $17/4$. The final scan still has to reach $5$.

For $p$ distinct positive **pair** rates the work is $O(n\log n + n(1+\min(p,n)))$ arithmetic operations. A final all-pairs scan costs $O(n^2)$ but occurs only after $n$ jumps at distinct positive rates, so $p\ge n$ in that case. Equality is possible. With rows $(1,0,0,0)$ and $(9,-1,0,1)$ on $[0,1]$, the two jumps have rates $2,1$ and reach radii $5,9$. A positive residual with rate zero remains. The final scan detects permanent incompatibility. This bound concerns the endpoint stage. It does not count bits.

At the endpoint optimum $r_0$, pass $(a_i-w_i r_0,b_i+w_i r_0,s_i,w_i)$ to either remaining solver. Feasibility at extra radius $v\ge0$ is exactly original feasibility at $r_0+v$. Every feasible original radius is at least $r_0$. Thus the shifted minimum gives the original minimum, as formalized by `shift` and `combined`. If no extra expansion is needed, keep the endpoint certificate. Otherwise use the new tight comparison in the original system. Its intercept decreased by its rate times $r_0$ in the shifted system. A zero-rate obstruction is unchanged. The reader checks the returned certificate on the original rows.

## Follow-up on new inputs

[Separate plan](edge-plan.md) · [Inputs](edge-cases.py) · [Timing code](edge-time.py) · [Raw readings](edge-readings.jsonl) · [Reader](edge-summary.py) · [Results](edge-summary.json)

We chose the follow-up after examining the first comparison. The two panels have different families, random seeds and sizes. They are separate experiments. On each new input, we timed the original batch solver, its prefix variant, the prefix variant of the middle-slope solver and the same LP interface. We also checked the unmodified middle-slope solver outside the timer. All 108 inputs gave exact certificates in agreement. Across these inputs the endpoint prepass used 218 positive-residual selections, at most five on one input, with no full scan fallback.

Each cell counts wins against the LP out of six. The first number uses the prefix and pivot. The second uses the prefix and middle slope.

| Family | 16 rows | 64 | 256 |
|---|---:|---:|---:|
| Spread | 4 / 5 | 0 / 0 | 0 / 0 |
| Repeated slopes | 6 / 6 | 6 / 4 | 6 / 3 |
| Shared solution | 6 / 6 | 5 / 4 | 1 / 0 |
| Boundary | 6 / 6 | 6 / 6 | 1 / 1 |
| Incompatible fixed rows | 6 / 6 | 6 / 6 | 6 / 6 |
| Varied rates | 4 / 1 | 0 / 0 | 0 / 0 |

The modified pivot solver beat the original on 95 inputs, losing 13. Against the LP it won 69 and lost 39. The modified middle-slope solver won 60 and lost 48. There were no ties. For example, with 256 repeated-slope rows, median times in milliseconds were 633.697 for the original, 14.654 for the modified pivot, 39.094 for the modified middle-slope version and 21.336 for the LP. On the 256-row varied-rate panel they were 1310.487, 159.319, 219.267 and 43.604. A tight bound on the number of failed batches does not determine which program is faster.

## Reproduction and limits

Linux x86-64, Python 3.12.16, SciPy 1.17.0, NumPy 2.3.5. One solver thread, presolve enabled. Process time includes construction, recovery and verification in both arms. Each input had one untimed warm-up per method. There were five timed calls per method on the first panel and four on the second. We compare per-input medians. Cell times are medians of those medians. The virtual host was shared, with concurrent workloads. Times vary and include Python overhead. Both plans were saved locally before their respective timing runs. No trusted timestamp or external registration was used. No inference to a population or to physical recordings is intended.

To check the saved records with only the standard library, run these commands here.

~~~sh
python3 -IB lp-summary.py | diff -u lp-summary.json -
python3 -IB edge-summary.py | diff -u edge-summary.json -
~~~

Fresh runs require SciPy. They write to separate files. Compare outcomes, not exact elapsed times.

~~~sh
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -IB lp-time.py > first-local.jsonl
python3 -IB lp-summary.py first-local.jsonl
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -IB edge-time.py > next-local.jsonl
python3 -IB edge-summary.py next-local.jsonl
~~~

The Lean statements address the mathematics of the prefix step. Neither the timing records, the Python code nor the LP implementation were verified in Lean.
