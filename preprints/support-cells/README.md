# Sharp coordinate partitions and delay certificates under box uncertainty

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 19 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**The same optimum can require a longer certificate.** With delay $t=0$ and displacement $d=7$, widening one side from $h=1$ to $h=2$ leaves the optimal radius at $41/14$. The shortest certificate grows from three model rows to four. Counting the required box inequalities as well, it grows from five to six.

The first part revisits the [earlier partition theorem](../certificate-stability/) by transporting positive weights through a chain of arbitrary length. Each nonterminal slope needs seven cells and the last slope needs five. The second part replaces fixed coordinates in the [synthetic delay model](../shortest-certificates/) by intervals.

| Result | Evidence |
|---|---|
| Equality of support families within each product of cells | [Local transfer](../../lean/IntervalCertificates/LocalCells.lean) and [chain transport](../../lean/IntervalCertificates/CellChain.lean) |
| Sharpness of each coordinate partition | [Witnesses](../../lean/IntervalCertificates/WitnessCells.lean), [separation](../../lean/IntervalCertificates/SeparateCells.lean) and [uniform equivalence](../../lean/IntervalCertificates/SharpCells.lean) |
| Distinct products with identical support families and the corollary for inclusion-minimal supports | Written arguments on page 2 |
| Rigidity for strict interior boxes and loss formulas for two triples | [Lean source](../../lean/IntervalCertificates/UncertainDelay.lean) |
| Feasibility and exact optimal radius for a coupled shift | [Lean source](../../lean/IntervalCertificates/ShiftedDelay.lean) and [rational vertex calculation](../../computations/delay-uncertainty/) |
| Dual attainment in all three regimes | [Lean source](../../lean/IntervalCertificates/BoxDual.lean) |
| Minimum sizes in the 64 contact patterns at each of three parameter ranges and in the shifted family | Written reduction on page 5 and [exact enumeration](../../computations/delay-uncertainty/check.py) with [reference results](../../computations/delay-uncertainty/expected.json) |

The contact counts describe configurations of a constructed mathematical witness. They give no probability estimates or field validation. The shift formula concerns the specified coupled displacements of coordinates 0 and 2.

## Relation to established results

The decomposition into minimal supports is an instance of the conformal decomposition principle discussed by [Müller and Regensburger](https://arxiv.org/abs/1512.00267). The piecewise affine dependence of an optimal value on the right-hand side is also classical. See [Multiparametric Linear Programming, Section 1.3](https://dept.aem.umn.edu/~./others/borrelli/Research/mainbook.pdf#page=31).

The questions specific to these models are which coordinate cuts are indispensable uniformly over the other slopes, which affine functions determine the radius for the stated displacement, and how few inequalities suffice at each contact. We make no priority claim.

## Citation

Gürcan, Melikhan (2026). *Sharp coordinate partitions and delay certificates under box uncertainty*. Research draft, Dizzy Audio Yazılım A.Ş., 19 December 2026. Include the revision identifier used.

To reproduce the manuscript, run pdfLaTeX twice on `paper.tex` with the AMS packages, booktabs, geometry and TikZ installed.
