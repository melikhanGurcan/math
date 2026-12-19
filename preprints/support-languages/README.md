# Counting certificate support families and prescribing gaps in active row counts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 20 December 2026 · Istanbul, Türkiye  
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**How many different answers survive a coefficient change?** The seven-block chain has 588,245 products of coordinate cells but only 193,411 different families of labelled certificate supports. Counting the families of inclusion-minimal supports gives exactly the same answer.

Within a single family the possible counts of active extra rows need not fill an interval. For example, the word `2066205` gives exactly one or three, omitting two. More generally, every subset of the first $k$ positive integers occurs at length $2k+(k\bmod 2)$ for both all and inclusion-minimal supports. Even the singleton containing $k$ requires this length. The measurement here is the number of positive extra-row weights. A physical interpretation would require a separate model.

**Does the answer change if zero is allowed?** Across all positive lengths, every finite set of positive counts, including the empty set, occurs simultaneously in both projections. The only further possibilities are $\{0\}$, $\{0,1\}$ and $\{0,1,2\}$. Although both projections have the same range over all inputs, they can differ for a fixed input. At slopes $(0,-1)$ the counts on all supports are $0,1,2$ and those on minimal supports are $0,1$. No shorter chain gives a disagreement.

## Verification map

| Manuscript result | Evidence |
|---|---|
| Section 2. Minimal families, inactive coordinates and a two-block collision | [Collision](../../lean/IntervalCertificates/Collision.lean) builds on [support decomposition](../../lean/IntervalCertificates/DecompositionAt.lean) |
| Theorem 2. Erasure of an arbitrary prefix and the terminal cases | [PrefixBarrier](../../lean/IntervalCertificates/PrefixBarrier.lean) |
| Theorem 1. Support equality and least words | [Real paths](../../lean/IntervalCertificates/AutomatonPaths.lean), [comparison](../../lean/IntervalCertificates/AutomatonCompare.lean), [lexical selection](../../lean/IntervalCertificates/AutomatonLex.lean), [family count](../../lean/IntervalCertificates/AutomatonCount.lean) |
| Section 4.1. Comparison and lexical updates | [Visible masks](../../lean/IntervalCertificates/MachineMask.lean), [bit positions](../../lean/IntervalCertificates/MachineTiles.lean), [reverse tests](../../lean/IntervalCertificates/MachineReverse.lean), [25 classes](../../lean/IntervalCertificates/MachinePairs.lean), [class semantics](../../lean/IntervalCertificates/MachineClass.lean), [54 lexical states](../../lean/IntervalCertificates/MachineSearch.lean) |
| Initial values and recurrence of the displayed ten-state table | [LanguageCounts](../../lean/IntervalCertificates/LanguageCounts.lean) |
| Theorem 3. Prescribed projections, including the minimal case | [First active row](../../lean/IntervalCertificates/PrescribedPivot.lean), [digit transitions](../../lean/IntervalCertificates/PrescribedSteps.lean), [length and padding](../../lean/IntervalCertificates/PrescribedEncoding.lean), [sharp common length](../../lean/IntervalCertificates/PrescribedProjection.lean) and [exact tests](../../computations/support-languages/check.py) |
| Theorem 4. Complete range over positive lengths | [Zero and one](../../lean/IntervalCertificates/PrescribedZero.lean) and [allShapes](../../lean/IntervalCertificates/PrescribedRange.lean) |
| Section 5.1. First disagreement at length two | [contrast, shorterEqual](../../lean/IntervalCertificates/PrescribedContrast.lean) |
| Reverse transition costs, witnesses and optimality | [OpeningStep](../../lean/IntervalCertificates/OpeningStep.lean), [ReverseCosts](../../lean/IntervalCertificates/ReverseCosts.lean), [ReverseSweep](../../lean/IntervalCertificates/ReverseSweep.lean) |
| Worst minimum and exact threshold over real slopes | [ProjectionBound](../../lean/IntervalCertificates/ProjectionBound.lean) and [RealThreshold](../../lean/IntervalCertificates/RealThreshold.lean) |
| Section 7. First gap for all supports | [Finite search and results](../../computations/support-languages/expected.json) |

The maximum recurrence and sharp threshold have Lean proofs from the real equations. For the separate counting problem, the [concrete refinement](../../lean/IntervalCertificates/MachineRefinement.lean) now discharges the hypothesis of the [transfer theorem](../../lean/IntervalCertificates/AutomatonReduction.lean). The resulting equality with the ten-state count holds at every length. The prescribed-set construction uses an absent start and a first active extra row. A minimal support retaining that row exists by decomposition. Every such sub-support has the prescribed count. See also the [seven-block study](../seven-block-gaps/) and [calculation notes](../../computations/support-languages/).

### Checking the minimum number of common suffixes

The [Lean state lower bounds](../../lean/IntervalCertificates/MachineMinimal.lean) use 225 and 60 access-word and suffix combinations. Section 4.1 gives a separate, written calculation of the minimum number of **suffixes** for separating the states of each fixed table. One suffix is tried at every state. Nine suffice for the comparison machine and five for the lexical machine. This latter witness uses one fewer suffix than the Lean experiment.

To reproduce the written calculation from the repository root, run this Python snippet. The letter pair $(x,y)$ has index $7x+y$. In each table the start state is zero. Prepending one letter takes a suffix column to a predecessor column. The loop closes under every such operation. The last test checks that each column distinguishes at most one of the required pairs.

```python
from runpy import run_path

ns = run_path("computations/support-languages/check.py")
_, paired, equal = ns["pair_dfa"]()
_, lexical, selected = ns["canonical_dfa"](paired, equal)

def verify(table, final, tests, pairs):
    def answer(i, word):
        for x in word:
            i = table[i][x]
        return final[i]

    if len(tests) != len(pairs):
        raise ValueError("witness sizes differ")
    if len({tuple(answer(i, w) for w in tests)
            for i in range(len(table))}) != len(table):
        raise ValueError("two rows coincide")

    columns = {tuple(final)}
    sizes = [1]
    while True:
        columns |= {tuple(v[j] for j in step)
                    for step in zip(*table) for v in columns}
        if sizes[-1] == len(columns):
            break
        sizes.append(len(columns))
    if any(sum(v[i] != v[j] for i, j in pairs) > 1 for v in columns):
        raise ValueError("one column distinguishes several required pairs")
    return sizes

a, b, c = 0, 6, 42
print(verify(paired, equal,
             [[], [a], [a,a], [a,a,b], [a,a,c], [a,b,a], [a,c,a], [b,a,a], [c,a,a]],
             [(2,1), (3,2), (7,4), (7,6), (10,3), (13,3), (16,7), (19,9), (22,9)]))
print(verify(lexical, selected,
             [[], [6], [0,6], [0,0,0], [0,0,6]],
             [(1,0), (5,1), (5,2), (7,2), (7,6)]))
```

The column counts at successive lengths are `[1, 6, 12, 20, 21]` and `[1, 5, 8, 10]`. The first list includes suffixes of length four even though an optimal separating collection uses words of length at most three.

## Citation

Gürcan, Melikhan (2026). *Counting certificate support families and prescribing gaps in active row counts*. Research draft, Dizzy Audio Yazılım A.Ş., 20 December 2026. Include the revision identifier used.

Build the article with two passes of pdfLaTeX on `paper.tex` with the AMS packages, booktabs, geometry and TikZ installed.
