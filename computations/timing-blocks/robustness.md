# When a shorter interval costs more exchanges

[Paper, Sections 5–7](../../preprints/timing-blocks/paper.pdf) · [Second plan](retry.md) · [Exact results](robust.json) · [Data preparation and attribution](README.md)

The seven earlier feature records keep their original labels and score order.
ES2011a is shown separately from the previous six. Both sensitivity checks
use these records only. They estimate neither a probability of mistiming nor
the accuracy of detecting people.

## Reproduce the calculations

Use Python 3.11+ in this directory. The first command uses the standard library.
The optional direct check needs NumPy. Neither reads waveforms or transcripts.

~~~sh
python3 -IB robust.py > repeated.json
cmp robust.json repeated.json
python3 -IB direct.py
~~~

* In `zero` the offset is zero. In `continuous` a single offset per meeting
  ranges over the closed interval from −500 through 500 ms using the original
  [label cells](cells.json). In `swaps_first` read the entries as exchanges,
  interval length and start. In `span_first` read them as length, exchanges
  and start. For continuous lookup the last entry gives the chosen offset.
  Optimize in printed order, preferring smaller numbers. An exchange changes
  two labels. Lengths and starts use retained seconds, with zero as the first
  start. Zero exchanges and zero length suffice for a nonpositive contrast.
  The continuous minimum is the rational contrast and the earliest attaining
  offset in milliseconds, before any exchange.
* In `jump` no exchanges occur. The minimum gives the contrast, the number
  of seconds before the change, and the two offsets in milliseconds. All
  seconds before the boundary use the first offset and all others use the
  second. Discontinuous lookup can skip or repeat annotation time. Every
  audio second appears exactly once. This describes uncertainty about lookup,
  without assuming a physical mechanism. A true `undefined` flag would
  indicate an empty eligible class at some setting. None occurred.
* At each split the direct calculation checks all pairs of offset cells,
  counting `full` triples of boundary and two offsets. The smaller count
  `checked` keeps the first representative per distinct partial table and
  transferred label. When the two labels at the transferred second coincide,
  the full assignment is unchanged from the preceding boundary, so it requires
  no new test. This omission also preserves the earliest minimizing boundary.
  The counts are operations on dependent data. They are not sample sizes.

In ES2011a at quota ten the shortest damaging span of 139 seconds uses
38 exchanges. Capping that at 37 increases the minimum to 141. A cap of
36 prevents sign erasure at the original alignment even with the whole
recording available. A single change in alignment without exchanges also
leaves a positive contrast. The four-second reversal in Section 6 uses
synthetic marks and impulses. The optional direct check includes that example.

## Verification

[PairedBudget](../../lean/IntervalCertificates/PairedBudget.lean)
proves the optimum for up to a specified number of local exchanges.
[PairedTradeoff](../../lean/IntervalCertificates/PairedTradeoff.lean)
proves the two exact spans for the synthetic family of local tables.
[PairedJump](../../lean/IntervalCertificates/PairedJump.lean)
checks the centering identity, two- and three-position split inequalities,
and four-position example margins. All these statements concern integer
tables or scores. They do not verify audio processing or the Python scans.

For the two priorities the main calculation compares 19,607 short strings
with direct enumeration of changed sets. The split scan is checked on all
20,439 triples of two label strings and one score string of length one to
three, allowing excluded seconds. On the reported records `direct.py` checks
the minima and ties using integer products for all 172,727,840 split
triples, including boundary splits and equal offsets. It also rechecks
the exchange priorities by binary search over widths and budgets with
independent prefix counts.

## Second acquisition pass

The [local plan](retry.md) preceded the second pass and the exploratory
analyses, with no independent timestamp. The [original plan](plan.md)
and estimates remain unchanged. In the same meeting order as the first
pass we requested Array1 channels 01, 02 and 05 from the same AMI mirror.
ES2011a already had a complete set and was skipped. Of 45 requested
channels, 11 were available. The remaining 34 still returned HTTP 503
after two attempts. There were 84 requests in all. No meeting supplied
a complete triple in this pass. There is no additional room-balanced
estimate. No channels were combined across attempts from different passes.

| Room | Meeting and missing channels in the second pass |
|---|---|
| Edinburgh | ES2009a (01,02), ES2010a (02), ES2012a (01,02), ES2013a (02), ES2014a (02,05), ES2015a (01,02,05), ES2016a (02) |
| Idiap | IS1006a (02,05), IS1007a (01,05), IS1008a (01,02,05), IS1009a (01,02,05) |
| TNO | TS3009a (01,02,05), TS3010a (01,02,05), TS3011a (01,02,05), TS3012a (01,02,05) |

The input labels and scores derive from the AMI Meeting Corpus, credited
to the AMI Consortium under CC BY 4.0. See the [source links](README.md)
for the license, waveform inventory and annotation caveats.
