# Shared timing shifts in recorded meetings

[Paper](../../preprints/meeting-overlap/paper.pdf) · [Finite shift criterion](../../lean/IntervalCertificates/ShiftConsensus.lean) · [Aggregate features](features.json) · [Results](expected.json)

Three recordings from the AMI Meeting Corpus give 3,331 complete one-second frames. How often can a common displacement explain the delays in a frame? On channels 01 and 05 the answer varies with annotated word overlap. Switching to channels 01 and 02 almost eliminates the difference. This dependence on the channel pair limits any interpretation in terms of source counts.

## Check the statistics

From this directory, use Python 3.11 or later. The first check needs only the standard library and the published aggregate counts.

~~~sh
python3 -IB check.py > repeated.json
cmp expected.json repeated.json
~~~

The input records a joint histogram for each meeting, pair and group. A row contains the peak span for ten and eight retained subframes, the correlation span for ten and eight, then the number of one-second frames with these four spans. The histograms contain no recording samples, individual identities, transcript text or time order. The check verifies the spans, integer radii, counts, group sizes and agreement of group sizes between pairs. To verify the signal processing, repeat the separate extraction below.

## What counts as overlap?

Use the common recording timeline with sample zero at time zero. Partition each file into consecutive complete seconds, dropping only the last incomplete second. Split each second into ten consecutive 100 ms subframes of 1,600 samples. Count the distinct annotation tracks with an active word at each midpoint 0.05, 0.15, …, 0.95 seconds into the frame. Use exact decimal times with the start included and end excluded. Each track counts at most once at a midpoint. Include word elements `w` except those flagged `punc="true"`. Ignore gaps, vocal-sound elements and all other tags.

- **Overlap** requires at least two midpoints with at least two active speakers each.
- **Solo** requires at least five midpoints with one active speaker each and none with more than one. The active speaker may change.
- **Other** covers the remaining frames, including periods outside timed words.

The [AMI transcription notes](https://groups.inf.ed.ac.uk/ami/corpus/transcription.shtml) describe manual transcripts with automatically aligned word times. These groups are proxies for simultaneous activity. Other frames can contain speech. The [recording notes](https://groups.inf.ed.ac.uk/ami/corpus/dataproblems.shtml) document a poorly worn headset in ES2002a, a missing beginning in ES2005a and microphone removal during part of IS1000a. The calculation uses array channels only. The timing labels can still be imperfect.

## Delay and radius in samples

Each pair uses Array 1 channel 01 as the first signal x. The second signal y is channel 05 for the main comparison or 02 for the sensitivity check. Use the supplied sample indices and 16 kHz, signed 16-bit PCM. Apply no gain correction, speech gate or alignment adjustment.

1. The **peak** lag in a subframe is the earliest index of the largest absolute sample in y minus the corresponding index in x.
2. The **correlation** lag is the smallest integer d from −10 through 10 maximizing the signed sum of x[i] times y[i+d] for i from 10 through 1589 inclusive. Use these same 1,580 indices at every candidate lag. Products and sums use signed 64-bit integers. There is no mean subtraction or normalization. Equal scores, including in silence, favor −10.
3. Sort the ten lags for each method independently. The smallest span S retaining k lags is the minimum last minus first lag in a consecutive block of k sorted values. Any retained set encloses at least k sorted positions, so one such block suffices. For k = 10 there is one block. For k = 8 there are three.
4. With real displacement and integer adjustment radius r for each of two timestamps, compatibility is equivalent to S ≤ 4r by `spanIff` in [ShiftConsensus.lean](../../lean/IntervalCertificates/ShiftConsensus.lean). Thus the minimum integer radius is ⌈S/4⌉. A correlation estimate is used as a lag in this mathematical test. The test cannot certify that the two samples came from the same physical event.

## Results

The table reports **median radius (number of frames passing at r = 2)**. Each group size gives the denominator. For even sample sizes the median averages the two central integer radii. Pooled rows weight each second equally. Both pairs use the same seconds.

### Main pair 01–05

| Meeting | Group | Seconds | Peak 10 | Peak 8 | Correlation 10 | Correlation 8 |
|---|---|---:|---:|---:|---:|---:|
| ES2002a | solo | 657 | 348 (0) | 122 (0) | 3 (293) | 2 (557) |
| ES2002a | overlap | 146 | 338.5 (0) | 110 (0) | 3.5 (27) | 2 (96) |
| ES2002a | other | 469 | 323 (0) | 97 (2) | 2 (274) | 1 (416) |
| ES2005a | solo | 184 | 331 (0) | 121 (0) | 2 (113) | 1 (171) |
| ES2005a | overlap | 59 | 322 (0) | 113 (1) | 3 (19) | 2 (44) |
| ES2005a | other | 234 | 339.5 (0) | 104.5 (0) | 1 (181) | 1 (226) |
| IS1000a | solo | 801 | 335 (0) | 124 (1) | 3 (339) | 2 (678) |
| IS1000a | overlap | 186 | 298.5 (0) | 105.5 (0) | 4 (37) | 2 (114) |
| IS1000a | other | 595 | 342 (0) | 126 (0) | 2 (380) | 1 (554) |
| Pooled | solo | 1642 | 338 (0) | 123 (1) | 3 (745) | 2 (1406) |
| Pooled | overlap | 391 | 321 (0) | 110 (1) | 3 (83) | 2 (254) |
| Pooled | other | 1298 | 336 (0) | 113.5 (2) | 2 (835) | 1 (1196) |

### Sensitivity pair 01–02

| Meeting | Group | Seconds | Peak 10 | Peak 8 | Correlation 10 | Correlation 8 |
|---|---|---:|---:|---:|---:|---:|
| ES2002a | solo | 657 | 254 (4) | 50 (80) | 1 (648) | 1 (657) |
| ES2002a | overlap | 146 | 226.5 (1) | 35.5 (29) | 1 (146) | 1 (146) |
| ES2002a | other | 469 | 265 (2) | 50 (45) | 1 (448) | 1 (466) |
| ES2005a | solo | 184 | 237.5 (0) | 47 (30) | 1 (183) | 1 (184) |
| ES2005a | overlap | 59 | 240 (0) | 41 (7) | 1 (59) | 1 (59) |
| ES2005a | other | 234 | 263.5 (2) | 44 (22) | 1 (231) | 1 (234) |
| IS1000a | solo | 801 | 282 (1) | 72 (42) | 1 (796) | 1 (799) |
| IS1000a | overlap | 186 | 203.5 (0) | 41 (24) | 1 (185) | 1 (186) |
| IS1000a | other | 595 | 319 (0) | 92 (20) | 1 (583) | 1 (595) |
| Pooled | solo | 1642 | 265 (5) | 61 (152) | 1 (1627) | 1 (1640) |
| Pooled | overlap | 391 | 220 (1) | 38 (60) | 1 (390) | 1 (391) |
| Pooled | other | 1298 | 286.5 (4) | 68.5 (87) | 1 (1262) | 1 (1295) |

With all ten correlation lags, 45.37% of solo frames and 21.23% of overlap frames pass on channels 01–05. The direction holds in each meeting. After retaining eight lags, the rates rise to 85.63% and 64.96%. The peak test with all ten lags admits no frame on this pair. With eight lags it admits just four across the three groups.

On channels 01–02, the corresponding ten-lag correlation rates are 99.09% and 99.74%. The order reverses and both rates approach the ceiling. The lag search itself restricts correlation spans to at most 20 samples and integer radii to at most five. Peak lags have a much wider range. Comparing pass rates alone cannot establish which estimate tracks physical delays better. Adjacent seconds share a room, recording and participants. This is a descriptive comparison of three meetings with no classifier training or independent test of detection accuracy. The data supply no evidence about rescue performance.

## Source credit and optional extraction

The AMI Consortium's [AMI Meeting Corpus](https://groups.inf.ed.ac.uk/ami/corpus/overview.shtml) and annotations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) per the [corpus licence](https://groups.inf.ed.ac.uk/ami/corpus/license.shtml). See J. Carletta (2006), *Announcing the AMI Meeting Corpus*, The ELRA Newsletter 11(1), pp. 3–5. Melikhan Gürcan selected three recordings, derived lag spans, grouped frames using aligned word times and aggregated the counts. The original rights remain with the source contributors.

Download the [manual annotations archive](https://groups.inf.ed.ac.uk/ami/AMICorpusAnnotations/ami_public_manual_1.6.2.zip) and save it as `manual.zip`. Its internal `00README_MANUAL.txt` identifies release 1.7, built by Jonathan Kilgour, 16 June 2014. The download name contains 1.6.2. The digest in [extract.py](extract.py) identifies the bytes used here.

For each of ES2002a, ES2005a and IS1000a, obtain the original three WAV files from the AMI mirror. Keep their filenames. Each entry below is a direct link.

| Recording | First | Main | Sensitivity |
|---|---|---|---|
| ES2002a | [ES2002a.Array1-01.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2002a/audio/ES2002a.Array1-01.wav) | [ES2002a.Array1-05.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2002a/audio/ES2002a.Array1-05.wav) | [ES2002a.Array1-02.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2002a/audio/ES2002a.Array1-02.wav) |
| ES2005a | [ES2005a.Array1-01.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2005a/audio/ES2005a.Array1-01.wav) | [ES2005a.Array1-05.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2005a/audio/ES2005a.Array1-05.wav) | [ES2005a.Array1-02.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2005a/audio/ES2005a.Array1-02.wav) |
| IS1000a | [IS1000a.Array1-01.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1000a/audio/IS1000a.Array1-01.wav) | [IS1000a.Array1-05.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1000a/audio/IS1000a.Array1-05.wav) | [IS1000a.Array1-02.wav](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1000a/audio/IS1000a.Array1-02.wav) |

Place the archive and all nine WAV files in one directory. Set `DATA` to that directory and run with Python 3.11 or later and NumPy. The extractor checks all ten SHA-256 values before processing. The original files stay local.

~~~sh
python3 -IB extract.py "$DATA" > recovered.json
cmp features.json recovered.json
~~~
