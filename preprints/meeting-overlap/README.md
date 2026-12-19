# Shared timing shifts in recorded meetings

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Does a common delay distinguish overlapping speech?** Among 391 seconds with overlapping word marks, 83 pass on one microphone pair and 390 pass on the other. Reusing the same seconds shows how sensitive this test is to microphone choice.

The study compares two estimates over 3,331 seconds of AMI meeting recordings. For each second we try to retain ten or eight of ten subframes with one common shift. The groups use word times obtained by automatic alignment. A shift test cannot establish how many speakers are present.

[Sources, aggregation rules and two sets of tables](../../computations/meeting-overlap/) · [Formal criterion for a quota](../../lean/IntervalCertificates/ShiftConsensus.lean). The signal processing and counts are separate computational results.

## Citation

Gürcan, Melikhan (2026). *Shared timing shifts in recorded meetings*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier and credit the AMI Consortium for the underlying data.

Use two passes of pdfLaTeX with AMS packages, geometry, TikZ and booktabs to build the paper.
