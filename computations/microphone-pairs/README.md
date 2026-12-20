# A paired test on six additional meetings

[Paper](../../preprints/microphone-pairs/paper.pdf) · [Plan](plan.md) · [Histograms](features.json) · [Exact results](expected.json) · [Formal exchange test](../../lean/IntervalCertificates/PairedExchanges.lean)

## Reproduction

From this directory, Python 3.11 or later suffices for the statistics.

~~~sh
python3 -IB check.py > repeated.json
cmp expected.json repeated.json
~~~

Each four-character key in the histograms gives the two pass bits at quota ten and then the two at quota eight. Within either pair the first bit is for 01 and 02, the second for 01 and 05. The output lists each two-bit histogram in order 00, 01, 10, 11. The labels solo, overlap and other stand for S, O and X as defined in the plan. No time order is stored. Changing a channel pair preserves the recording second. Only the last incomplete second is dropped.

Within a meeting use the fraction passing on 01 and 02 minus the fraction passing on 01 and 05. Subtract this quantity for S from that for O. Compute the averages within rooms, then across rooms. Positive values indicate greater pair dependence in this direction in O. The signed statistic can change sign. The minimum label exchange uses the exact margin in the paper. A separate enumeration checks every pair of three-cell tables of sizes one through six (6,889 cases).

## Selection and limitations

The earlier study used ES2002a, ES2005a and IS1000a. The analysis plan here fixes candidate lists, the availability rule, signs, two quotas and weights. Its SHA-256 is recorded in check.py. This is a local record, without an external timestamp. During the acquisition pass some requests returned HTTP 503. After bounded retries the following complete channel triples were available first. Keep this fixed selection for replication even if availability later changes.

| Room | Included | Earlier incomplete triples in the list |
|---|---|---|
| Edinburgh | ES2006a, ES2008a | ES2003a, ES2004a, ES2007a |
| Idiap | IS1004a, IS1005a | IS1001a, IS1003a |
| TNO | TS3007a, TS3008a | TS3003a, TS3004a, TS3005a, TS3006a |

Two non-punctuation entries in ES2008a lacked a usable time interval and were skipped. This handling was specified when the input was parsed. Every track still had timed words. No meeting was replaced based on results. The [recording notes](https://groups.inf.ed.ac.uk/ami/corpus/dataproblems.shtml) also flag a lapel microphone loss for ES2008a. The measurements here use Array1. See [rooms](https://groups.inf.ed.ac.uk/ami/corpus/meetingrooms.shtml), [meeting identifiers](https://groups.inf.ed.ac.uk/ami/corpus/meetingids.shtml) and [word alignment](https://groups.inf.ed.ac.uk/ami/corpus/transcription.shtml). Seconds in one meeting are dependent. There is no independent reference count of physical sources in this analysis.

## Optional signal extraction

Use Python with NumPy. Place the [annotation archive](https://groups.inf.ed.ac.uk/ami/AMICorpusAnnotations/ami_public_manual_1.6.2.zip) in a separate directory as manual.zip. Keep the original WAV filenames listed below. Set DATA to that directory. The [extractor](extract.py) verifies all 19 file hashes, checks the PCM format, uses exact decimal time boundaries and 64-bit signed dot products. The maximum absolute product sum is at most 1,580 times 2 to the power 30.

~~~sh
python3 -IB extract.py "$DATA" > recovered.json
cmp features.json recovered.json
~~~

| Meeting | Reference | Pair A | Pair B |
|---|---|---|---|
| ES2006a | [01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2006a/audio/ES2006a.Array1-01.wav) | [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2006a/audio/ES2006a.Array1-02.wav) | [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2006a/audio/ES2006a.Array1-05.wav) |
| ES2008a | [01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2008a/audio/ES2008a.Array1-01.wav) | [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2008a/audio/ES2008a.Array1-02.wav) | [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/ES2008a/audio/ES2008a.Array1-05.wav) |
| IS1004a | [01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1004a/audio/IS1004a.Array1-01.wav) | [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1004a/audio/IS1004a.Array1-02.wav) | [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1004a/audio/IS1004a.Array1-05.wav) |
| IS1005a | [01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1005a/audio/IS1005a.Array1-01.wav) | [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1005a/audio/IS1005a.Array1-02.wav) | [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/IS1005a/audio/IS1005a.Array1-05.wav) |
| TS3007a | [01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/TS3007a/audio/TS3007a.Array1-01.wav) | [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/TS3007a/audio/TS3007a.Array1-02.wav) | [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/TS3007a/audio/TS3007a.Array1-05.wav) |
| TS3008a | [01](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/TS3008a/audio/TS3008a.Array1-01.wav) | [02](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/TS3008a/audio/TS3008a.Array1-02.wav) | [05](https://groups.inf.ed.ac.uk/ami/AMICorpusMirror/amicorpus/TS3008a/audio/TS3008a.Array1-05.wav) |

The AMI Consortium's [AMI Meeting Corpus](https://groups.inf.ed.ac.uk/ami/corpus/) and annotations are provided under [CC BY 4.0](https://groups.inf.ed.ac.uk/ami/corpus/license.shtml). See J. Carletta (2006), *Announcing the AMI Meeting Corpus*, The ELRA Newsletter 11(1), 3–5. Melikhan Gürcan selected additional meetings, grouped frames by aligned words and calculated paired lag outcomes. Only pooled counts are redistributed. Original rights remain with the respective contributors.
