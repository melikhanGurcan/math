# Revision history

## 19 December 2026 · Research draft

The first manuscript studies a fixed 26-row interval model. It includes a description of all normalized attaining multipliers, three sharp error radii and an exact open interval for a two-centre shift. The calculation directory reconstructs witnesses without using the displayed formula for the primal point. No public release date has been assigned.

## 19 December 2026 · Endpoint supplement

The [supplement](computations/optimal-dual-certificates/endpoints/ENDPOINTS.md) treats the boundary cases omitted by the strict slack condition. For the simultaneous shift it separates uniqueness of the normalized optimal multiplier from uniqueness of a shortest such multiplier. The original PDF and its LaTeX source remain unchanged.

## 19 December 2026 · Full delay axis and connected pentagons

Two new research drafts treat distinct families. The [delay profile](computations/full-delay-axis/) includes all thirteen breakpoints and fourteen open intervals. The [pentagon chain](computations/connected-pentagons/) gives a growing gap between shortest support and rounded fractional packing. The first manuscript and its supplement retain their original scope. See the [proof map](CONTENTS.md) for the remaining written arguments.

## 19 December 2026 · Normalized vectors on a chain

The revised chain manuscript records the completed formal connection between the explicit primal matrix and the shortest-vector count. The proof now includes the deletion criterion, distinct cut counts, a Hamiltonian tour and the packing over all improving sets. A separate [coordinate comparison](computations/shortest-vectors/) uses exact elimination and word lifts. It also exhibits a larger feasible support missed by the word table.

## 19 December 2026 · Size distribution

Sections 5 and 6 of the [chain paper](preprints/connected-pentagons/paper.pdf) extend the shortest-vector calculation to every inclusion-minimal support. The [coefficient formula](lean/IntervalCertificates/Distribution.lean) counts normalized real certificates of each size. The [companion program](computations/support-distribution/) compares the formula, a four-state recurrence and small instances enumerated directly. The known univariate sequence is identified separately.

## 19 December 2026 · Stability under independent changes of slope

The [support theorem](lean/IntervalCertificates/AllSupports.lean) characterizes the entire region where every feasible support agrees with the original chain. A [separate calculation](computations/coefficient-stability/) investigates all real slopes. Its written partition theorem goes beyond the formal stability result.

## 19 December 2026 · Conditioning a delay model

The [fourth manuscript](preprints/certificate-stability/) joins the coefficient theorem to the synthetic model through a coordinate slice. The [new calculation](computations/conditioned-delay/) gives sharp endpoints and an obstruction to direct selection. A [single command](computations/verify.py) reproduces nine tables. [Licensing by material](LICENSE.md) applies to this revision.

## 19 December 2026 · Correspondence and first public edition

The four manuscripts now include both correspondence addresses. The [research contact](README.md) and [citation record](CITATION.cff) list the institutional mailbox and a direct address for the author. The statements, proofs, computations and numerical results are unchanged.

## 19 December 2026 · Uniform cuts and interval uncertainty

The [fifth manuscript](preprints/support-cells/) adds a Lean proof of the coordinate classification and a sharp box-displacement formula. [Exact support calculations](computations/delay-uncertainty/) distinguish the cost of original rows from the cost including side bounds. The [overview](overview.pdf) groups the five drafts into three related research families. The [audit](lean/Audit.lean) now covers 212 selected declarations and the [calculation runner](computations/verify.py) checks ten tables.

## 20 December 2026 · Sharp sizes and support families

The [box paper](preprints/shortest-box-proofs/) proves the minimum sizes previously derived by enumeration for positive shifts. The [support family paper](preprints/support-languages/) counts distinct families and constructs prescribed sets of active extra-row counts. Both papers include a map from claims to evidence. The [overview](overview.pdf) now covers seven manuscripts. Twelve tables are reproducible with one command. The [Lean audit](lean/Audit.lean) checks the axiom dependencies of 255 selected declarations.

## 20 December 2026 · Common settings and gaps in feasible counts

The new [acoustic paper](preprints/acoustic-catalogues/) gives a two-receiver example with three or five emitting sites and a construction for prescribed sets. The [seven-block paper](preprints/seven-block-gaps/) treats a different question about active rows. The two notions of count have separate models and proofs.

The [shifted-box revision](preprints/shortest-box-proofs/) classifies all fourteen support counts. The [chain revision](preprints/support-languages/) connects real supports with finite paths and proves the sharp length threshold in Lean. The exact counts of families still use finite minimization in Python. The collection contains nine research drafts, fifteen calculation tables and an audit of 369 selected declarations.

## 20 December 2026 · Missing arrivals, spurious peaks and measured timing features

The direct and reflected arrival equations now lead to a complete Lean classification of the six-window example across twelve independent perturbations. The proofs include the exact four-site boundary cases and grid resolution for simultaneous alternatives. A second paper studies missed arrivals and spurious windows under separate budgets. A measurement note examines a common receiver-shift assumption on individual binaural room responses, then tests synthetic unions of measured features. Its sensitivity check varies the feature window by one sample.

The count of support families on a chain now has a formal link to the ten-state recurrence. Separate state lower bounds use short distinguishing words. The new material contains no field validation.

## 20 December 2026 · Resource bounds, shared shifts and parallel paths

The [imperfect observation model](preprints/imperfect-peaks/) now has a formal derivation from real arrival equations with separate budgets. The [resource paper](preprints/isolated-windows/) determines how many windows and sites are needed for gaps, including when some ordinary labels are isolated. The [timing paper](preprints/robust-shifts/) studies a common displacement across peak choices and shows how rounding changes a test on annotated arrivals.

The [clock-path paper](preprints/clock-paths/) counts optimal supports after expanding one row into parallel paths. The [chain paper](preprints/support-languages/) now includes a formal construction for prescribed counts, a classification including zero and the shortest disagreement between all and minimal supports.

The collection contains fourteen research drafts. The [calculation runner](computations/verify.py) compares twenty-one tables. The [Lean audit](lean/Audit.lean) lists 561 selected declarations. The revision adds 36 Lean modules.

## 20 December 2026 · Hidden peaks, clock offsets and recorded meetings

The [hidden peak study](preprints/hidden-peaks/) distinguishes peaks missing from a known catalogue from peaks at unknown real locations. The [group study](preprints/group-counts/) extends the minimum group count to every feasible site total in the central block. Its [one-site example](lean/IntervalCertificates/GroupJump.lean) proves an arbitrarily large increase in the required number of groups. The general Lean criterion uses two graph statements proved in the paper.

The [clock rounding study](preprints/clock-rounding/) tests all pairs of clock offsets using a finite set of pairs for each retained set. The [meeting study](preprints/meeting-overlap/) compares two channel pairs on the same 3,331 seconds of AMI recordings. The association between timing compatibility and annotated word overlap is sensitive to the microphone pair.

The [network paper](preprints/clock-paths/) now gives the signed count for distinct shortest-path unions. The [joint prescription paper](preprints/joint-projections/) proves a sharp factor of three between the largest counts on all and inclusion-minimal supports, and gives a finite decision procedure.

The collection contains nineteen research drafts. The [calculation runner](computations/verify.py) compares 26 tables. The [Lean audit](lean/Audit.lean) lists 694 selected declarations. This revision adds 30 Lean modules.

## 20 December 2026 · Exact group minima and paired observations

[GroupComplete](lean/IntervalCertificates/GroupComplete.lean) closes the earlier two graph inputs with a direct matching argument and explicit constructions. A [new paper](preprints/group-ratio/) gives the sharp multiplicative effect of one more site, including the exception at three ordinary labels. A [paired comparison](preprints/microphone-pairs/) examines six further meetings in three rooms and checks the sensitivity to exchanges of labels.

Five papers have additional results. [Hidden peaks](preprints/hidden-peaks/) gives tight and rejecting certificate sizes. [Group counts](preprints/group-counts/) includes a second proof. [Clock rounding](preprints/clock-rounding/) identifies a minimal five-label case. [Clock paths](preprints/clock-paths/) proves the interval sum and inversion. [Joint projections](preprints/joint-projections/) expands the finite count and investigates persistence.

There are 21 research drafts, 31 reference tables and 866 selected Lean declarations in the axiom audit. Publication here records the current state of the work. Scientific priority, independent review and field performance remain open.

## 20 December 2026 · Additional sites, shared centres and timing sensitivity

The [delay-group study](preprints/group-ratio/) now derives a sharp joint formula for positive increments, the threshold-dependent ratio and an inverse budget test. [Joint projections](preprints/joint-projections/) gives a written proof with finite checks of the exact stabilization length. Its Lean upper bound has explicit hypotheses. A [new study](preprints/shared-centers/) investigates the cost of common hidden times. The [timing study](preprints/timing-blocks/) reports a shortest interval test on one additional meeting, a shortfall in the planned sample and separate exploratory results on earlier recordings. All four manuscripts remain research drafts.

## 20 December 2026 · Installed sites, exact stabilization and timing changes

[Fixed installations](preprints/anchored-sites/) separate an obstruction in an existing graph from a shortage of empty slots. Planning for a known increase may cost one additional group. The earlier [redesign bounds](preprints/group-ratio/) continue to allow a new layout at each total.

[Joint support projections](preprints/joint-projections/) now prove the trajectory correspondence and the four remaining finite premises in Lean. The stabilization result includes cap zero, and the classification distinguishes the first two lengths. This supersedes the conditional proof status recorded earlier. The numerical counts of distinct spectra remain computations.

[Shared hidden times](preprints/shared-centers/) now cover any number of zero radii when at least two centres are available. A one-centre characterization describes the exceptional gaps. [Timing shifts](preprints/timing-blocks/) add an exchange budget and a single timing change. No new meeting triple was obtained on retry. The additional measurements are exploratory.

The previous audit description retained a stale total. The current total counts the explicit queries in [Audit.lean](lean/Audit.lean), independently of the number of article statements.

## 20 December 2026 · Capacity under installation masks

[Local capacity](preprints/masked-capacity/) asks how many pairs a delay group can contain while keeping all its source counts in a prescribed set. Two forbidden counts suffice after preprocessing. A second approach produces a graph and an upper-bound certificate.

[Joint support counts](preprints/joint-projections/) now include a proof of the four-pair correction and a reverse calculation of the cap-nine table. [Shared windows](preprints/shared-centers/) classify mixed radii for one centre and describe when pairwise tests for a shared clock suffice. [Bounded timing changes](preprints/timing-blocks/) study the seven existing recordings. A further acquisition attempt yielded no additional complete meeting.

## 20 December 2026 · A least expansion for common timing

[Clock repair](preprints/clock-repair/) gives a verifiable optimum or a permanent obstruction when each radius has its own expansion rate. Removing a whole observation removes both of its constraints. The [fixed-tolerance study](preprints/shared-centers/) reduces triple checks to a selected pair and observations with exterior slopes.

[Masked capacity](preprints/masked-capacity/) adds proofs for partition tables, bounds for a sparse sweep and a checkable format for excluding a larger size. The formal matching argument is conditional on barrier existence. [Two changes of annotation time](computations/timing-blocks/double.md) reuse seven meetings with a separate calculation of the minima.

[Joint support counts](preprints/joint-projections/) now include Lean evaluations for caps zero through two. The [reverse calculation](computations/joint-projections/reverse.py) previously handled small caps incorrectly when called directly. The cap-three and cap-nine command-line tables are unchanged. [Small cases](computations/joint-projections/small.py) check the correction.

## 20 December 2026 · Stable edge choices and adaptive clock repair

[Matching and local capacity](preprints/masked-capacity/) now includes an existence proof for the formerly assumed matching barrier in the finite simple graph model. We give the maximum weight of independently switchable edges preserving matching size, and a separate analysis for preserving every source count.

[Joint support sets](preprints/joint-projections/) include formal counts of 36 persistent pairs and 40 total at cap three. The [clock paper](preprints/clock-repair/) adds a batch algorithm, a strictly decreasing rate and a geometric bound. It reports results on all 60 timing inputs, including losses on small cases.

[Meeting contrasts](preprints/timing-blocks/) now distinguish the sign of a minimum from the signs of individual schedules. The earlier comparison of minima across models did not imply agreement of all schedules. Both quotas in ES2008a have witnesses of both signs. These checks reuse existing data.

## 20 December 2026 · Preserving every count across a range

The [local capacity paper](preprints/masked-capacity/) now gives all feasible widths for switching edges while preserving each possible source count. The simultaneous requirement can be stricter than the most restrictive individual query.

At cap four the [support counts](preprints/joint-projections/) are 103 and 104 at lengths ten and eleven, then 105. Four other pairs occur at shorter lengths.

For [clock repair](preprints/clock-repair/) a new method removes a whole middle slope at each failure. We give the sharp count and a faster endpoint test. [Two separate comparisons](computations/clock-repair/lp-study.md) include losses against the LP interface and two missing numerical proposals on ill-scaled stress cases.

For [timing shifts](preprints/timing-blocks/) we give sharper bounds and a separate exploratory calculation of the minima on the existing meeting series. No new recording was added.

## 21 December 2026 · When separate tests suffice

The [timing paper](preprints/timing-blocks/) gives a pair-segment criterion for mixtures and exact piece counts for a family of certificates. The discrete search handles 27 earlier unresolved examples. Two of them require splitting in this calculation. In a separate synthetic panel 724 of 1,024 profiles have both means defined on every path. All 724 were certified.

The [clock paper](preprints/clock-repair/) separates active pairs, middle slopes and their union. Simultaneous clearing can miss a shortcut by an unbounded factor in update count. The [long panel](computations/clock-repair/long-study.md) compares step counts and process times with exact output checks.

The [joint projections paper](preprints/joint-projections/) classifies the final two possible widths for every cap at least two and gives their first lengths. The [local capacity paper](preprints/masked-capacity/) treats signed prices and shows why a single multiplier can underestimate the cost. The accompanying manuscripts remain research drafts.

## 21 December 2026 · Two shortcuts and three sharp thresholds

The [clock study](preprints/clock-repair/) now exhibits a single family where both individual rules take three updates while their union takes arbitrarily many. The [timing study](preprints/timing-blocks/) locates the transition in minimum affine piece count and gives examples requiring $2M-3$ pieces even with distinct ratios.

For minimal counts capped at $k \ge 2$, the [joint catalogue](preprints/joint-projections/) can be filtered by width from length $3k-2$. The [capacity paper](preprints/masked-capacity/) gives sharp size requirements for consecutive strict gaps and a sharp supremum for the gap normalized by the core size times the price cap. These four revisions add five reproducible reference tables. The papers remain research drafts.

## 21 December 2026 · One step before the width test works

At length $3k-3$ the [support catalogue](preprints/joint-projections/) misses exactly $k-1$ eligible pairs for $k\ge4$. The [timing draft](preprints/timing-blocks/) gives sharp piece bounds when the pooled mean is affine in the class share.

The [clock example](preprints/clock-repair/) separates three update rules without a tie at any visited failure. The [layout study](preprints/masked-capacity/) identifies when integral charges close the price gap and when several positions can be sharp together. These revisions add five reference tables. The claim index distinguishes formal results from written arguments and separate computations.
