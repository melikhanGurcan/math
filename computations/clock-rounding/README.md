# Clock rounding and worst-case timing shifts

[Paper](../../preprints/clock-rounding/paper.pdf) · [Ordered pair proof](../../lean/IntervalCertificates/PhaseCriterion.lean) · [Expected table](expected.json)

Run in this directory with Python 3.11 or later. The standard library suffices.

~~~sh
python3 -IB check.py > repeated.json
cmp expected.json repeated.json
~~~

## Where the times come from

Use the same 96 comparisons and seven labels as the [shared-shift data](../robust-shifts/). The [dEchorate working table](https://github.com/Chutlhu/dEchorate/blob/d3e664f1e7a7d46241d7f7b3b3761448686b9537/data/echo_pickpeaking.csv) supplies the decimal times. See [Di Carlo et al.](https://doi.org/10.1186/s13636-021-00229-0) and the [repository notice](../robust-shifts/ECHO-LICENSE.txt). Interpret entries as seconds and multiply by 48,000 with exact rational arithmetic.

Melikhan Gürcan reduced each first microphone time modulo two samples. Add the corresponding [lag](../robust-shifts/differences.json) to this residue to recover the second time modulo the same translation. This subtracts one even integer from both times of each comparison. Such a shift commutes with rounding ties to even and cancels in the difference, including at ties. To regenerate the [residues](residues.json), pass the original CSV to the extractor. It checks the source digest and all differences before emitting any data.

~~~sh
python3 -IB extract.py /path/to/echo_pickpeaking.csv > recovered.json
cmp residues.json recovered.json
~~~

## Reading the checks

Within each row the first label must be retained. The threshold is eight samples of span, equivalent to a two-sample radius per time. The five columns compare unrounded lags, lags rounded as differences, separately rounded timestamps at zero offset, the worst offset pair with an adaptive choice of labels, and one fixed choice of labels valid at every offset pair. Each choice of phases admits a new fitted displacement.

The phase enumeration includes each tie modulo two and an interior point between consecutive ties. At an open interval crossing zero, translating a phase by two adds the same even integer to all times of that clock. The relative spans are unchanged. The program cross-checks all seven-by-seven directed pair extrema for every row. Histogram keys measure the difference between the last two optimal spans. Added and lost rows are numbered from zero. The final synthetic example is in span units, in the same order as the five columns. This is a reanalysis of a single development table, with no new measurement of label accuracy.
