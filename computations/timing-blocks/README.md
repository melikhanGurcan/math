# A timing shift or a contiguous label error

[Draft](../../preprints/timing-blocks/paper.pdf) · [Primary plan](plan.md) · [Exploratory supplement](supplement.md) · [Lean](../../lean/IntervalCertificates/PairedInterval.lean) · [Results](expected.json)

## What can be checked

Run Python 3.11+ from this directory. The main calculation needs only the standard library.

~~~sh
python3 -IB check.py > repeated.json
cmp expected.json repeated.json
~~~

Each [feature record](features.json) gives paired scores for quotas ten and eight. Read `-`, `0`, `+` as −1, 0, 1. O and S denote overlap and single-track activity as defined in the plan. X is excluded but occupies time. The first position is the third complete recording second. Positive offsets look up later annotation times. The keys in `labels` are in units of 100 ms. The two panels are never combined.

* In `alignments`, each `shortest` pair gives length and zero-based start in retained seconds, with [0,0] for an already nonpositive contrast. The two group sums and counts give the exact contrast stored as a rational. `rotation` is the negative control. An unavailable statistic has JSON value null. The earlier six follow the [paired study](../microphone-pairs/) with two seconds removed at both ends before comparison.
* The exploratory `continuous` calculation uses [changes in labels](cells.json) on the closed interval from −500 to 500 **milliseconds**. Each `first` string applies at −500. Apply the [position, class] replacements at successive numerical time keys, including the indicated time. Each `residues` list locates all possible word-boundary collisions modulo 100 ms. The extractor checks that every usable endpoint falls on an integer millisecond. The last cell is the singleton +500. `nonpositive` lists left-closed, right-open intervals, with a null upper endpoint meaning up to and including +500. `minimum_block` is the least tuple of length, start and offset. A room or common minimum reports contrast followed by the earliest offset. Only lookup time moves, never a waveform.
* `Paired.blockIff` and `Paired.capacitySharp` certify the margin criterion for one local table. `Paired.capacityMono` proves monotonicity under enlargement. The Python scan is checked against explicit permutations on 19,607 sequences of lengths one through five. X needs only one representative score. This checks ties and the earliest admissible start. Lean does not process recordings or verify the Python code.

## Acquisition audit

The primary plan was recorded locally before requesting new recordings. There was no external timestamp. Sixteen candidates were attempted, at most twice per channel. The following channels still returned HTTP 503. Their absence reflects availability during acquisition. Only ES2011a was complete. The planned three-room summary is therefore undefined.

| Room | Meeting and unavailable Array1 channels |
|---|---|
| Edinburgh | ES2009a (01), ES2010a (01), ES2012a (01,05), ES2013a (01), ES2014a (01,05), ES2015a (02,05), ES2016a (01) |
| Idiap | IS1006a (01,02,05), IS1007a (01,02,05), IS1008a (02,05), IS1009a (01,02,05) |
| TNO | TS3009a (01), TS3010a (02), TS3011a (01,02,05), TS3012a (01,02,05) |

The zero-success fallback in the primary plan did not apply. After the first successful extraction and before reading its numerical contrasts, a separate exploratory analysis on the earlier six meetings was added. Those prior baseline outcomes were known. The continuous sweep was added after examining the discrete contrasts. Two unaligned ES2008a words were skipped. Rotate only within each retained meeting. Overlap in word marks is a proxy with no calibration to physical source counts.

## Optional extraction and attribution

Use [ES2011a channel 01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2011a/audio/ES2011a.Array1-01.wav), [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2011a/audio/ES2011a.Array1-02.wav), [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2011a/audio/ES2011a.Array1-05.wav), [the previous 18 files](../microphone-pairs/README.md) and [manual.zip](https://groups.inf.ed.ac.uk/ami/AMICorpusAnnotations/ami_public_manual_1.6.2.zip). Keep the original WAV filenames. Use an external folder DATA with all [22 pinned inputs](sha256.json). The first command also needs NumPy and reads the recordings. The second takes only the annotation archive and the retained lengths in features.json.

~~~sh
python3 -IB extract.py "$DATA" > recovered.json
cmp features.json recovered.json
python3 -IB boundaries.py "$DATA/manual.zip" > rebuilt.json
cmp cells.json rebuilt.json
~~~

The AMI Consortium distributes the [AMI Meeting Corpus](https://groups.inf.ed.ac.uk/ami/corpus/) and annotations under [CC BY 4.0](https://groups.inf.ed.ac.uk/ami/corpus/license.shtml). See [identifiers](https://groups.inf.ed.ac.uk/ami/corpus/meetingids.shtml), [alignment](https://groups.inf.ed.ac.uk/ami/corpus/transcription.shtml), [recording caveats](https://groups.inf.ed.ac.uk/ami/corpus/dataproblems.shtml) and J. Carletta (2006), *Announcing the AMI Meeting Corpus*, The ELRA Newsletter 11(1), 3–5. Melikhan Gürcan derived the time-ordered categorical scores, grouped labels and changes in this directory. No audio, transcript text or individual track identifiers are distributed. The underlying material remains credited to its contributors.

## Two changes with one variation budget

The [two-change calculation](double.md) uses three consecutive lookup offsets, a minimum middle duration and a bound on the sum of both jump sizes. It reuses the existing scores and labels. The full calculation covers the seven meetings, both lag quotas, three dwell bounds and seven budget settings, including a separate eleven-point grid. The short run checks zero budget and its right limit on the continuous interval.

[Plan](double-plan.md) · [Short table](double.json) · [Full table](double-full.json) · [Lean](../../lean/IntervalCertificates/PairedDouble.lean) · [Optional independent check](double-direct.py)

## Is the original sign uniform?

Two linear forms at the extremes of a count ratio interval certify a strictly positive contrast on twelve of the fourteen series under any two timing changes on the full offset interval. Both ES2008a series have schedules of either sign. The earlier sign comparison concerned the minima under one and two changes. Here we compare each schedule with the zero offset.

[Plan](sign-plan.md) · [Method and reproduction](sign.md) · [Short table](sign.json) · [Full table](sign-full.json) · [Lean](../../lean/IntervalCertificates/PairedSign.lean) · [Independent check](sign-direct.py)

## Exact minima from count ratios

The [planned interval comparison](slice-plan.md) gives exact minima in ten of fourteen continuous cases and thirteen grid cases. A separate exploratory calculation splits at the ratio of a candidate's two class counts. It certifies every minimum under two changes on the full interval and the eleven-point grid. The search starts from zero offset. A stationary candidate alone can fail.

[Method and reproduction](slice.md) · [Planned results](slice-full.json) · [Standalone search](slice-refine.py) · [Exact certificates](slice-refine.json) · [Independent check](slice-direct.py) · [Lean bounds](../../lean/IntervalCertificates/PairedSlice.lean) · [Lean optimality](../../lean/IntervalCertificates/PairedTilt.lean)

## When a mixture defeats a single certificate

A three-position profile has discrete minimum 3/2 and a mixture at 4/3. Fixing one label recovers the minimum. On the 27 previously unresolved synthetic profiles, a search using only labels and scores certified 25 minima globally and two by splitting. A further 724 defined profiles were also solved. These are synthetic checks.

[Criterion and reproduction](ratio.md) · [Plan](ratio-plan.md) · [Certificates](ratio.json) · [Additional profiles](ratio-full.json) · [Affine construction](ratio-affine.json) · [Direct checks](ratio-direct.py) · [Formal equivalence](../../lean/IntervalCertificates/PairedRatioComplete.lean)

## A movable endpoint

The [anchor calculation](anchor.md) derives the exact length returned by the supporting-pair routine on the contact family. A single prefix merge suffices to recover the optimal count. Reproduce the [short table](anchor.json) with `python3 -IB anchor.py` or the [extended table](anchor-full.json) with `python3 -IB anchor.py --full`. The additional negative-anchor scan was chosen after examining the first grid.

## A pooled mean affine in the class share

With the same positions retained, the pooled mean is constant. A positive target needs at most two Bernstein pieces whenever all mixtures pass. At target zero one constant centre suffices. A negative target can require many pieces, with exact counts for a sequence of sign blocks. The calculation also treats varying pooled means that are affine in the first share. It compares 11,250 synthetic triples with direct segment tests and checks 25,024 proper prefixes.

[Method and formal scope](mean.md) · [Exact calculation](mean.py) · [Results](mean.json) · [Sections 30–33](../../preprints/timing-blocks/paper.pdf)
