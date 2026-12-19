# Sharp resource bounds for gaps in acoustic source counts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can four or six pulses fit the observations when five cannot?** With one missed path and one spurious window allowed at each receiver, eight windows per receiver and eight possible sites suffice. Both resources are minimal for two separated runs of counts in this model.

We allow arbitrary simple graphs within the separated delay groups of [Source counts with missed arrivals and spurious windows](../imperfect-peaks/). Ordinary labels can be isolated. Additional late labels can only receive single hits. Write $D$ and $F$ for the smaller budgets across receivers for missed paths and spurious windows, respectively. The joint minima for $r\ge 2$ runs are

$$
N_* = F+D+4r-2,\qquad M_* = \max\{r(3r-2),D+4r-3\}.
$$

Theorem 1 also treats fixed resources. Theorem 2 constructs any prescribed nonempty set of counts within a specified central interval at the least possible site count. Only the right endpoints of its runs enter the cost. Theorem 3 minimizes the number of groups when the global site cap is sufficiently large. Section 6 gives a counterexample to dropping that condition.

## Evidence

| Result | Verification |
|---|---|
| Arrival and error model | [BudgetFormula](../../lean/IntervalCertificates/BudgetFormula.lean) gives the interval reduction under separation. [BudgetRuns](../../lean/IntervalCertificates/BudgetRuns.lean) applies the necessary resource bounds to schedules. |
| Window and site costs | [IsolatedRuns](../../lean/IntervalCertificates/IsolatedRuns.lean) proves necessity. [IsolatedGraphs](../../lean/IntervalCertificates/IsolatedGraphs.lean) and [IsolatedSharp](../../lean/IntervalCertificates/IsolatedSharp.lean) construct graphs attaining the bounds. |
| Prescribed count sets | [IsolatedCross](../../lean/IntervalCertificates/IsolatedCross.lean) constructs the groups and [IsolatedInverse](../../lean/IntervalCertificates/IsolatedInverse.lean) proves the exact cost. [BudgetInstall](../../lean/IntervalCertificates/BudgetInstall.lean) turns graph realizations into schedules with distinct sites. |
| Least number of groups | Written proof and [finite checks](../../computations/isolated-windows/). |

The observations are synthetic. Each selected site emits one pulse. No inference about people in a real environment follows from these results.

## Citation

Gürcan, Melikhan (2026). *Sharp resource bounds for gaps in acoustic source counts*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build with two passes of pdfLaTeX on the source with the AMS packages, booktabs, geometry and TikZ installed.
