# Rights and reuse

**Copyright © 2026 Melikhan Gürcan**  
Licensor and author • Melikhan Gürcan  
Affiliation • Dizzy Audio Yazılım A.Ş.

These terms cover the original contributions in this revision. Each file has one applicable license according to its role.

| Material | License |
|---|---|
| Original Lean proofs, Python programs and Lake project configuration | [Apache License 2.0](LICENSES/Apache-2.0.txt) |
| Manuscripts, including their LaTeX sources and figures, explanatory text, original result tables in JSON and citation metadata | [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) |

For code redistribution, retain the required notices, include the license and mark changed files as required by section 4. For adaptations of written work, credit the author, identify the source and license, and indicate changes. The full texts govern. This summary adds no conditions.

Suggested attribution for the collection — Melikhan Gürcan, *Mathematics: formal proofs and exact calculations*, Dizzy Audio Yazılım A.Ş., 2026. Identify the specific paper, revision and applicable license when reusing a result.

The proprietary AI research architecture used in this research is outside the distributed materials. No access to it is required for the supplied proofs and calculations. This notice does not curtail any rights granted in the included materials. No endorsement by the author, institution or software providers is implied.

## Dependencies and third-party material

The dependency manifest and toolchain pin identify separately obtained software. Lean, Mathlib, their dependencies and the Python interpreter are subject to their own terms. Their source trees and compiled libraries are not distributed here. The pinned package set includes eight Apache-2.0 packages and the MIT-licensed Lean CLI package. Consult each upstream revision for its terms. Bibliographic references, third-party names and the license texts themselves retain their respective status. These licenses apply only to rights the licensor can grant.

The [binaural timing indices](computations/binaural-timing/indices.json) are adapted from Jon Francombe, *IoSR Listening Room Multichannel BRIR dataset*, Institute of Sound Recording, University of Surrey, UK, 2017, [DOI 10.15126/surreydata.00813511](https://doi.org/10.15126/surreydata.00813511), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Melikhan Gürcan selected four angles and 22 channels and extracted timing features. See the [data note](computations/binaural-timing/) for the original source, transformations and reproduction procedure. No raw response files are included.

The [shared-shift calculations](computations/robust-shifts/) include derived lags and amplitude ranks. The listening-room features adapt the same CC BY 4.0 data by Jon Francombe. Room A–D features derive from the Institute of Sound Recording's RealRoomBRIRs. The labelled differences use the dEchorate development table. See the [source and transformation note](computations/robust-shifts/README.md), [RealRoomBRIRs notice](computations/robust-shifts/ROOM-LICENSE.txt) and [dEchorate notice](computations/robust-shifts/ECHO-LICENSE.txt). Original source rights remain with the respective contributors.

The [meeting histograms](computations/meeting-overlap/features.json) adapt the AMI Consortium's [AMI Meeting Corpus](https://groups.inf.ed.ac.uk/ami/corpus/) and annotations under [CC BY 4.0](https://groups.inf.ed.ac.uk/ami/corpus/license.shtml). Melikhan Gürcan selected three meetings, paired channels and derived grouped lag-span frequencies. See the [measurement note](computations/meeting-overlap/) for sources and changes. No audio or transcripts are included. The [two-clock residues](computations/clock-rounding/residues.json) use the same dEchorate development table and [upstream notice](computations/robust-shifts/ECHO-LICENSE.txt) as the shared-shift calculations. The [two-clock note](computations/clock-rounding/) describes the transformation.

The [paired microphone frequencies](computations/microphone-pairs/features.json) adapt the AMI Consortium's [AMI Meeting Corpus](https://groups.inf.ed.ac.uk/ami/corpus/) and annotations under [CC BY 4.0](https://groups.inf.ed.ac.uk/ami/corpus/license.shtml). Melikhan Gürcan selected six other recordings and tabulated simultaneous pass indicators. The [replication note](computations/microphone-pairs/) lists the files, transformations and credits.

The [timing and block study](computations/timing-blocks/) adapts the AMI Consortium's [AMI Meeting Corpus](https://groups.inf.ed.ac.uk/ami/corpus/) and annotations under [CC BY 4.0](https://groups.inf.ed.ac.uk/ami/corpus/license.shtml). Melikhan Gürcan derived time-ordered categorical scores and overlap labels from one additional recording and six earlier meetings. The exchange budgets, single timing changes, bounded-jump profiles, [two-change study](computations/timing-blocks/double.md) [sign analysis](computations/timing-blocks/sign.md) and [ratio bounds](computations/timing-blocks/slice.md) reuse these derived data. No audio, transcript text or individual track identifiers are included.

The optional [clock comparison](computations/clock-repair/lp-study.md) and [longer panel](computations/clock-repair/long-study.md) call SciPy with HiGHS. The distribution contains original scripts, synthetic inputs and results. SciPy and HiGHS are separate dependencies with their own licenses.
