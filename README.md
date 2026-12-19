# Mathematics

**Melikhan Gürcan** · Dizzy Audio Yazılım A.Ş. · Istanbul, Türkiye  
[Overview](overview.pdf) · [Manuscripts and proofs](CONTENTS.md) · [Reproduce the calculations](computations/verify.py) · [Lean 4](lean/) · [Citation](CITATION.cff) · [Licenses](LICENSE.md)

## AI-assisted mathematical research with checkable results

Melikhan Gürcan developed a **proprietary AI research architecture** at Dizzy Audio Yazılım A.Ş. to investigate mathematical questions arising from acoustic inverse problems. The system supported this work on sparse certificates in linear optimization. The formal proofs and exact calculations can be checked without access to it.

**What changes when information is added to a model?** In a synthetic delay problem, fixing three variables leaves the optimal radius unchanged. Yet one shortest four-row proof becomes five distinct three-row proofs. Restoring a single variable invalidates one of them. [Read the four-page paper](preprints/certificate-stability/paper.pdf) · [Check the counterexample](lean/IntervalCertificates/Conditioning.lean) · [Inspect all five triples](computations/conditioned-delay/)

**What stays the same when coefficients vary?** Across an entire family of sparse linear systems, exactly the same certificate supports remain possible if and only if every designated slope exceeds one. In a seven-block example all 636 minimal vectors change while every support survives. [Formal theorem](lean/IntervalCertificates/AllSupports.lean) · [Exact examples](computations/coefficient-stability/) · [Proof map and citation](preprints/certificate-stability/)

## Reproduce the evidence

From the repository root use Python 3.11 or later. The ten checks use the standard library. For the formal proofs use the [pinned Lean environment](lean/).

~~~sh
python3 -IB computations/verify.py
cd lean
lake build
lake env lean Audit.lean
~~~

The audit reports the axioms of 212 selected declarations. It does not measure how much of each paper has been formalized. The [catalogue](CONTENTS.md) distinguishes machine-checked results, written proofs and finite computations.

## Linear optimization

[**Sharp coordinate partitions and delay certificates under box uncertainty**](preprints/support-cells/paper.pdf)

Which changes preserve every certificate support? We find the coarsest partition of each slope that works for all settings of the other slopes. In a second problem, enlarging an interval can raise the shortest proof from three to four model rows even when the optimal radius stays at $41/14$.

[Article and citation](preprints/support-cells/) · [Uniform coordinate theorem](lean/IntervalCertificates/SharpCells.lean) · [Matching primal and dual values](lean/IntervalCertificates/BoxDual.lean) · [Exact calculations](computations/delay-uncertainty/)

[**Shortest dual certificates along a delay axis**](preprints/shortest-certificates/paper.pdf)

One breakpoint has a five-row certificate that disappears on both sides. We classify the minimum radius, shortest support and number of shortest multipliers for every real delay in a fixed interval system.

[Article and citation](preprints/shortest-certificates/) · [Lean proofs](lean/) · [Exact calculations](computations/full-delay-axis/) · [Scope and status](CONTENTS.md)

[**Shortest dual certificates on a chain of pentagons**](preprints/connected-pentagons/paper.pdf)

Can fractional packing predict the number of rows needed for a shortest certificate? In a connected family the gap grows without bound. We compute the gap and count the shortest certificates as a function of chain length. The [Lean theorem](lean/IntervalCertificates/LinearSystem.lean) counts the normalized real vectors. A [second calculation](computations/shortest-vectors/) recovers their coordinates directly. Sections 5 and 6 count every inclusion-minimal certificate by size. For two blocks there are eleven such certificates, only one of which is shortest. [Distribution and exact checks](computations/support-distribution/)

[Article and citation](preprints/connected-pentagons/) · [Lean proofs](lean/) · [Exact calculations](computations/connected-pentagons/) · [Scope and status](CONTENTS.md)

[**Optimal dual certificates under simultaneous measurement shifts**](preprints/optimal-dual-certificates/paper.pdf)

When can a change in a measurement centre reduce the shortest proof of optimality? For one interval system, a single affine expression distinguishes a unique multiplier from a whole segment of multipliers. Both endpoints of the segment use fewer inequalities than any point in its interior.

[Article and citation](preprints/optimal-dual-certificates/) · [Lean proofs](lean/) · [Exact calculations](computations/optimal-dual-certificates/) · [Scope and status](CONTENTS.md)

[**Endpoint supplement**](computations/optimal-dual-certificates/endpoints/ENDPOINTS.md)

For a simultaneous shift of two centres, the minimum support stays at six wherever the optimal radius is $47/17$. At the right endpoint there is a continuum of normalized optimal multipliers, but just one of them uses six rows. At the left endpoint two do. [Exact intervals and Lean proofs](CONTENTS.md#supplement-on-endpoint-certificates)

## Reading the collection

The [catalogue](CONTENTS.md) maps claims to declarations. The [revision history](history.md) records changes in scope. Each paper has its own LaTeX source and citation. The exact calculations use rational arithmetic on synthetic inputs. They give no field performance or human detection guarantee.

## Research disclosure

OpenAI ChatGPT and Codex assisted with mathematical arguments, counterexamples, formal proofs, software, tests and writing. The author is responsible for the claims and their presentation. The five manuscripts await peer review. The results do not establish research priority, autonomous discovery or field performance. The private system is outside the scope of the [licenses](LICENSE.md).

## Research and collaboration

For scientific correspondence, independent replication or technology partnerships, contact Melikhan Gürcan at [team@dizzyaudio.com](mailto:team@dizzyaudio.com). You can also reach the author directly at [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com).

Independent checks of the boundary cases and counterexamples are particularly welcome. A useful report identifies the manuscript, statement, revision and a minimal reproducing example.
