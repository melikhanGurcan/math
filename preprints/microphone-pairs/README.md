# Paired lag tests across three meeting rooms

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Does the effect of changing microphones vary with overlap?** For each complete second of a meeting we subtract two pass indicators, holding the first channel fixed. The average difference was larger during marked overlap in six out of six new meetings. Using equal weight for each room, the contrast was 22.21 percentage points with all ten lags and 13.79 with any eight.

In ES2008a only three pairs of exchanged labels could erase the primary contrast. This is a worst-case sensitivity calculation. It does not estimate the frequency of alignment errors.

[Earlier observations](../meeting-overlap/) · [Analysis plan](../../computations/microphone-pairs/plan.md) · [Joint frequencies and sources](../../computations/microphone-pairs/) · [Proof of the exchange criterion](../../lean/IntervalCertificates/PairedExchanges.lean)

The proof concerns three-cell tables of scores. Audio, annotations and numerical processing are separate. No inference about the number of people or rescue effectiveness follows.

## Citation

Gürcan, Melikhan (2026). *Paired lag tests across three meeting rooms*. Research draft, Dizzy Audio Yazılım A.Ş. Include the revision identifier. The AMI Consortium supplies the underlying data under CC BY 4.0.

Use two passes of pdfLaTeX with AMS packages, geometry, TikZ and booktabs.
