# How far is a binaural response from a common time shift?

[Research note](../../preprints/binaural-timing/paper.pdf) · [Proof of the spread test](../../lean/IntervalCertificates/TimingSpread.lean)

Run `python3 -IB check.py` here. The standard library suffices for the table in [expected.json](expected.json). All arithmetic after peak selection is integer arithmetic. Masks represent all 1,793 nonempty subsets with at most three elements from 22 sites. Each bit passes if every feature has a counterpart within tolerance in each direction, independently in each retained dimension. A separate direct calculation checks two candidate comparisons per query and configuration. There is no time alignment or gain fitting in this step.

## Source and optional extraction

[indices.json](indices.json) contains derived zero-based sample indices. Jon Francombe, *IoSR Listening Room Multichannel BRIR dataset*, Institute of Sound Recording, University of Surrey, UK, 2017. [DOI 10.15126/surreydata.00813511](https://doi.org/10.15126/surreydata.00813511) · [source and documentation](https://github.com/IoSR-Surrey/IoSR_ListeningRoom_BRIRs/tree/d36af1bbd0f4083a9f9ee678ff8f499044e851a7) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Changes by Melikhan Gürcan include selection of channels and angles, reduction of response arrays to four peak times per channel, and construction of synthetic feature sets. No raw recordings are included.

To regenerate, obtain the MATLAB files for 0.0, 2.5, 5.0 and 15.0 degrees from the linked revision. With Python, NumPy and SciPy installed, pass the directory containing those four files to the optional reader. It verifies the SHA-256 values before decoding.

~~~sh
python3 -IB extract.py /path/to/IoSR_ListeningRoom_BRIRs_MATLAB > reproduced.json
cmp indices.json reproduced.json
~~~

Keys are head angles in degrees and one-based loudspeaker channels. Entries are left primary, left later, right primary and right later. Ear order follows section 3.2 of the dataset documentation. The two low-frequency channels 4 and 10 are excluded. Each later peak is an operational window maximum. Its identity as a reflection is unknown.

## Scope

The spread statistic uses individual measured responses. Combining indices across channels creates synthetic unions with known membership, without waveform addition. Real mixtures can suppress peaks or move them. The output contains neither a source count for a recorded emergency nor a field accuracy estimate.

## Sensitivity of the later maximum

After inspecting the results we varied the upper endpoint by one sample. Run `python3 -IB sensitivity.py` with the same directory argument as the reader. At 239 samples one of 352 indices changes. At 241 none changes. This diagnostic is separate from the main table.
