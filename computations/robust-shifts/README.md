# Sensitivity of a shared shift

[Paper](../../preprints/robust-shifts/paper.pdf) · [Endpoint test](../../lean/IntervalCertificates/ShiftConsensus.lean) · [Common choice](../../lean/IntervalCertificates/ShiftRobust.lean) · [Sharp rounding bound](../../lean/IntervalCertificates/ShiftRounding.lean)

Use Python 3.11 or later in this directory. The two table checks use only the standard library.

~~~sh
python3 -IB check.py > reproduced.json
cmp expected.json reproduced.json
python3 -IB quantization.py > repeated.json
cmp rounding.json repeated.json
~~~

## Measurements and transformations

[features.json](features.json) holds eight response blocks and one independent table of labelled path differences. Each response is represented by the second receiver's primary peak sample minus the first receiver's, followed by two hexadecimal strings. Each string encodes a permutation of 0 through 193, in offset order. Larger bytes win, including the earlier sample in an amplitude tie. The primary is the earliest absolute maximum in the first 4,096 samples. Later candidates are samples 48 through 241 after each primary. A feature may represent a different arrival after an endpoint change. No waveform is included.

- The four listening blocks adapt Jon Francombe's *IoSR Listening Room Multichannel BRIR dataset*, Institute of Sound Recording, University of Surrey, UK, 2017. [Source](https://github.com/IoSR-Surrey/IoSR_ListeningRoom_BRIRs/tree/d36af1bbd0f4083a9f9ee678ff8f499044e851a7) · [DOI](https://doi.org/10.15126/surreydata.00813511) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Melikhan Gürcan selected the four MATLAB angles 0.0, 2.5, 5.0 and 15.0 degrees, excluded one-based channels 4 and 10 and converted the other 22 responses per angle to timing differences and ranks.
- A through D adapt the Institute of Sound Recording's [RealRoomBRIRs](https://github.com/IoSR-Surrey/RealRoomBRIRs/tree/b41d237c03d1fe535810954ac4a8496f4e88f8fc) (2016). Each 48 kHz SOFA file contributes 37 entries in source order. We retain receiver order and check the zero delay field. [Upstream notice](ROOM-LICENSE.txt).
- The labelled data are differences computed from the [development table](https://github.com/Chutlhu/dEchorate/blob/d3e664f1e7a7d46241d7f7b3b3761448686b9537/data/echo_pickpeaking.csv) in the dEchorate repository. See [Di Carlo et al. (2021)](https://doi.org/10.1186/s13636-021-00229-0) for context and the [repository notice](ECHO-LICENSE.txt). We treat these working annotations as decimal seconds. They are not a certified reference for measurement accuracy. Each row compares microphone i+1 with i in a five-microphone array for the same source. Iterate over 0 through 29, omit every fifth microphone as a starting point, then iterate over sources 0 through 3. Columns are direct, ceiling, floor, west, south, east and north. [differences.json](differences.json) contains the exact rational differences scaled by 48,000. Only the label rows in features.json round these lags to whole samples, with ties going to the even integer.

## Reading the numbers

[expected.json](expected.json) reports 18,915 inclusive windows per block. The reference triple for offsets 48 through 240 gives the smallest integer radius for the whole block, the number passing individually at radius two and the maximum number sharing one displacement at radius two. The radius is the permitted change of **each timestamp**, in samples. The displacement can be real. A lag span of eight is just feasible at radius two.

The two minimum radii for each setting retain at least 90% (20 or 34) and then all responses. Both the selected responses and the shift are fixed across the windows in a setting. The fixed setting uses the reference, nearby uses upper endpoints 239 through 241 at lower endpoint 48, and wide includes every window containing at least 48 samples. In contrast, the extrema under width_at_least_48 refit the shift each time. Adjacency in the full sweep changes exactly one endpoint by one sample.

[rounding.json](rounding.json) reports row totals before and after rounding for each quota. The direct label counts toward the quota when required. Rows in rounded_only use zero-based indexing. For instance row 76 enters at quota five with the direct label required. An exhaustive subset calculation checks the best spans. These are deterministic compatibility tests on reused measurements.

## Optional extraction from upstream

Place the four angle files, four 48 kHz room files and the CSV together under the filenames in [extract.py](extract.py). It verifies all nine SHA-256 values before loading. This step needs NumPy, SciPy and the netCDF C shared library. The CSV-only command uses the Python standard library.

~~~sh
python3 -IB extract.py /path/to/data > recovered.json
cmp features.json recovered.json
python3 -IB quantization.py /path/to/data/echo_pickpeaking.csv > fractions.json
cmp differences.json fractions.json
~~~
