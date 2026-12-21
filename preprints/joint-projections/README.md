# Joint prescription of all and minimal support counts

Melikhan Gürcan · Dizzy Audio Yazılım A.Ş. · 21 December 2026 · Istanbul, Türkiye\
Institutional correspondence · [team@dizzyaudio.com](mailto:team@dizzyaudio.com)  
Direct author contact · [melikhangurcan@hotmail.com](mailto:melikhangurcan@hotmail.com)  
Research draft · [PDF](paper.pdf) · [LaTeX](paper.tex) · [License](../../LICENSE.md)

**Can every minimal support use at most two extra rows while some certificate uses six?** Yes. In the chain of [the companion paper](../support-languages/), the slope word `531631` has attainable counts 1 through 6 on all supports and 1 through 2 on inclusion-minimal supports. Six is the largest possible under that restriction. Requiring **exactly two** on each minimal support lowers the largest possible count to four.

For each fixed input, write $P$ for the set of counts on all supports and $Q$ for the set on minimal supports. A count records strictly positive extra rows. Minimality compares the entire labelled support. These are mathematical counts with no physical source interpretation.

## Results

If every member of $Q$ is at most $k$, all active extra rows lie within the final $3k$ positions. The bound is sharp for every positive $k$. For such $k$, to decide joint realizability over every positive length, test ordinary inputs of lengths 1 through $3k+2$ and inputs of length $3k$ whose initial pair is absent. Each digit takes one of seven possible values. The original decision theorem uses the second test alone from length $3k+3$. Appendix B sharpens this threshold to $3k$ for positive $k$. Appendix C includes the case $k=0$.

The [table](../../computations/joint-projections/) gives all forty possible pairs for $Q$ contained in the range 0 through 3. Thirty-six of them occur at each length from nine onwards. The remaining four contain zero and occur only on short chains.

## Can a pair first appear later than its largest count?

Yes. At cap three the word **5316630** gives $P=\{1,3,4,5,6\}$ and $Q=\{1,3\}$ in both starting modes. Six steps would suffice to pay six times. Yet paying six times in six steps under this cap forces the missing count **two** into $P$. Seven is the shortest possible length.

[Theorem 10](paper.pdf) gives the exact point from which the largest count suffices. Let $k\ge2$ and let $R_k$ be the stable set of pairs under the cap $Q\subseteq\{0,\ldots,k\}$. Compute it at length $3k$ with the initial pair absent. For either starting mode and every $m\ge3k-2$,

$$
(P,Q)\text{ occurs at length }m
\quad\Longleftrightarrow\quad
(P,Q)\in R_k \ \text{ and }\ P\subseteq\{0,\ldots,m\}.
$$

At the threshold one word works in both modes for each qualifying pair. If $N=|R_k|$, the sizes at $3k-2,3k-1,3k$ are $N-2,N-1,N$. In particular only the two interval pairs below can first appear in the last two steps.

The threshold is sharp for unrestricted inputs at every $k\ge2$ and for the absent start at every $k\ge3$. For $k\ge3$ take $P=\{1,\ldots,3k-3\}\setminus\{2\}$ and $Q=\{1,\ldots,k\}\setminus\{2\}$. A shortest word is 531 followed by $k-3$ copies of 631 and then 6630. At cap two the unrestricted example is $P=Q=\{2\}$ with word 0016. The absent start admits 016 and in fact passes the width test at every positive length.

Appendix I gives the proof. It replaces prefixes by shorter words that agree on the coordinates read by the remaining digits. A finite set of residual rows repeats after three steps once the count sets have been expanded. A second calculation keeps the full count and the three lowest counts to show why a gap at two costs an extra step.

## What goes wrong one step earlier?

At length $m=3k-3$, exactly **$k-1$** stable pairs pass the width test but cannot occur, for every $k\ge4$. Both starting modes lose the same pairs. With $J_r=\{1,\ldots,r\}$, the missing pairs have the following form.

| $P$ | $Q$ | Range |
|---|---|---|
| $J_m\setminus\{2\}$ | $J_k\setminus\{2\}$ | All $k\ge4$ |
| $J_{m-1}\setminus\{1,2\}$ | $J_k\setminus\{1,2\}$ | All $k\ge4$ |
| $J_{m-1}\setminus\{3\}$ | $J_k\setminus\{2,3\}$ | All $k\ge4$ |
| $J_{m-1}$ | $J_k\setminus\{i,i+1\}$ | $3\le i\le k-2$ |

For example, at $k=5$ the last row has $P=J_{11}$ and $Q=\{1,2,5\}$. Twelve positions cannot realize it. The thirteen digits **5316600631631** do. Across the four last lengths $3k-3$ through $3k$, the sizes are $N-2k-1,N-2,N-1,N$. The three increases are $2k-1,1,1$.

[Theorem 11, Appendix J](paper.pdf) also classifies all stable pairs with maximum $3k-4$, $3k-3$ or $3k-2$. The argument uses a [finite language calculation](../../computations/joint-projections/early.py) for unbounded caps. Lean proves the constructions and the reduction conditional on the terminal language comparison. The calculation establishes that comparison separately. At cap three the starting convention matters. Of 31 eligible pairs, the absent start realizes 29 and the unrestricted start realizes 24 at length six.

## What does one large count force?

**A count one below the largest possible already forces both sets to be intervals.** [Theorem 9](paper.pdf) covers every integer $k\ge2$ and every length $m$ under $Q\subseteq\{0,\ldots,k\}$. If some member of $P$ is at least $3k-1$, there are exactly two possibilities across lengths. Each row gives all permitted lengths in either start mode.

| All supports $P$ | Minimal supports $Q$ | Lengths | A shortest word |
|---|---|---|---|
| $\{1,\ldots,3k-1\}$ | $\{1,\ldots,k\}$ | $m\ge3k-1$ | 31 followed by $k-1$ copies of 631 |
| $\{1,\ldots,3k\}$ | $\{1,\ldots,k\}$ | $m\ge3k$ | 531 followed by $k-1$ copies of 631 |

At $k=4$, a single count of eleven forces every minimal count from one to four and every all-support count from one to eleven. Only twelve remains optional. At $k=1$ a two-step unrestricted input can also include zero.

Appendix H proves the restriction by [inserting repeated bits](../../lean/IntervalCertificates/JointTerminal.lean) in the count masks. A finite check covers one three-step cycle. Closure for unbounded lengths uses commutation with each update on the relevant rows. The [separate program](../../computations/joint-projections/terminal.py) rebuilds the rows and tests both word families.

## When do the pairs stabilize?

**For every positive integer $k$, the first stable length is $3k$.** Theorem 3 uses a finite replacement of the first seven digits. A suffix reads one of five possible sets of coordinates. A necessary remaining-cost inequality filters the prefix records. Each surviving restriction can be matched by an unrestricted prefix of the same length. If $0\notin P$, existence at any positive length can be tested at just one length, $3k$. At $k=9$, 15,698 distinct pairs occur over all positive lengths. Exactly 15,694 occur at every length from 27 onwards.

A separate proposition in the appendix holds **without a bound on $Q$**. Every attainable pair without zero in $P$ occurs at every length from its own first appearance. The proof checks a finite inclusion of full record sets from lengths seven to eight, then uses induction. The four exceptional pairs with zero in $P$ can only occur at lengths one and two.

## Which lengths are possible?

Let $I_j=\{0,\ldots,j\}$ and suppose $Q\subseteq I_k$. Each attainable pair has exactly one of the following sets of positive lengths.

| Target | All possible lengths |
|---|---|
| $(I_1,I_1)$ | 1 and 2 |
| $(I_0,I_0)$, $(I_2,I_1)$, $(I_2,I_2)$ | 2 only |
| $0\notin P$ | Every length from a unique first length $a$, with $3\le a\le 3\max(1,k)$ |

The least common threshold is $3\max(1,k)$. In particular it is three when $k=0$. The pair $(I_0,I_0)$ is present at length two and gone at length three.

## How many distinct pairs occur at each length?

Theorem 5 gives the following exact counts. The last column counts distinct pairs in the union over all positive lengths.

| Cap on $Q$ | Length 1 | 2 | 3 | 4 | 5 | Every length from 6 | Short exceptions | All lengths |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 | 1 | 1 | 1 | 1 | 2 |
| 1 | 1 | 3 | 4 | 4 | 4 | 4 | 3 | 7 |
| 2 | 1 | 4 | 6 | 10 | 11 | 12 | 4 | 16 |

At cap zero, the unique pair changes from $(\{0\},\{0\})$ at length two to $(\varnothing,\varnothing)$ at length three. Looking only at the number of pairs would miss the change. At any cap, the number of short exceptions is the number of entries of the list $0,1,1,2$ at most $k$, counting both occurrences of one. The [witness table](../../computations/joint-projections/small.json) gives explicit words for every persistent pair in the three rows.

## Which pairs first appear at lengths eight and nine?

At cap three the unrestricted and absent-start lists coincide from length seven through nine. Theorem 6 gives the following counts.

| Start | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Unrestricted | 1 | 4 | 7 | 14 | 20 | 24 | 34 | 35 | 36 |
| Absent | 2 | 5 | 11 | 16 | 23 | 29 | 34 | 35 | 36 |

Only one pair joins the list at each of the last two steps. The word `31631631` realizes $P=\{1,\ldots,8\}$, and `531631631` realizes $P=\{1,\ldots,9\}$. Both have $Q=\{1,2,3\}$ in either mode. No shorter input can attain the corresponding largest count. Adding the four short exceptions to 36 gives **40 distinct pairs** over all positive lengths in the unrestricted model.

The [independent enumeration](../../computations/joint-projections/nine.py) gives [shortest words](../../computations/joint-projections/nine.json). The formal proof uses a different certificate. For each output it gives a seven-letter record and a suffix, separately for each starting mode. To rule out missing outputs it checks that every admissible absent-start prefix has a matching representative for the suffix's filter. The four nonempty filters require 3,107 suffix comparisons altogether. Section 4 decodes the masks into ordinary sets.

### Running the witnesses

After building the [Lean project](../../lean/), run this from its directory. The first two commands inside Lean print the counts through length seven. The next two give 35 each. Both nine-letter lists contain 36 distinct keys, and the final numerical expression gives 40.

~~~sh
lake env lean --stdin <<'LEAN'
import IntervalCertificates.JointNineExact
import IntervalCertificates.JointNineShort
open IntervalCertificates.Pentagons.Projection.Joint.Growth
open FiniteMasks Counting.Third
#eval sizes [a1,a2,a3,a4,a5,a6,a7]
#eval sizes [b1,b2,b3,b4,b5,b6,b7]
#eval (outputs a7 false free8).length
#eval (outputs b7 false fixed8).length
#eval outputs a7 true free9
#eval outputs b7 true fixed9
#eval (outputs a7 true free9).eraseDups.length + Counting.Small.extras 3
#print axioms Counting.Third.counts
#print axioms Counting.Third.eight_iff
LEAN
~~~

The Boolean in `outputs` selects a one-letter or two-letter suffix. The table argument selects the starting mode. The executable examples display witnesses. Exhaustion and the connection to real inputs come from the proofs below.

## Which persistent pairs fit at cap four?

Theorems 7 and 8 give **105 persistent pairs and 109 pairs over all positive lengths**. For every length $m\ge10$, a persistent pair occurs exactly when $P\subseteq I_m$. This criterion holds for either start, including the empty pair. At ten it retains 103 pairs. At eleven it adds one pair, and at twelve it adds the last pair.

| First length | All counts $P$ | Minimal counts $Q$ | Witness in either mode |
|---:|---|---|---|
| 11 | 1 through 11 | 1 through 4 | `31631631631` |
| 12 | 1 through 12 | 1 through 4 | `531631631631` |

The certificate in Appendix G works one layer at a time. For each filter, a forward check identifies a matching successor or a live coordinate that violates a necessary inequality. An incoming witness for each stored row proves reachability on the selected coordinates. At the last layer, 793 rows yield 105 distinct capped outputs. The proof checks both directions of the correspondence between the rows and the output list.

The [separate calculation](../../computations/joint-projections/twelve.py) reports [shortest witnesses](../../computations/joint-projections/twelve.json). At nine it finds 96 pairs in each mode, while the width criterion alone retains 99. The three missing mask pairs are `(502,18)`, `(504,24)` and `(1018,26)`. For instance, the pair with $P=\{1,2,4,5,6,7,8\}$ and $Q=\{1,4\}$ first appears at ten with word `5316006631`. This test of the lower endpoint uses Python. The formal proof covers all lengths from ten onward.

## Does a second enumeration give the same count?

Yes. The [right-to-left calculation](../../computations/joint-projections/reverse.py) starts at the last visible pair, reconstructs possible suffixes and trims cells that cannot contribute to a capped solution. The [full run](../../computations/joint-projections/reverse-full.json) at length 27 reduces 62,773 distinct final records to 15,694 persistent outputs. Including short exceptions gives 15,698 over all positive lengths. The sorted outputs have the same digest as the forward enumeration. Appendix D describes the different states and pruning rule.

## Evidence

The formal declarations below are in `IntervalCertificates.Pentagons.Projection.Joint`.

| Claim | Source |
|---|---|
| Real supports and finite paths with strict inclusion tested on visible labels | [transfer, finiteAt](../../lean/IntervalCertificates/JointPaths.lean) |
| Deleting an absent pair and a free step preserves both projections | [strip](../../lean/IntervalCertificates/JointStrip.lean) |
| Retaining a row in a minimal support and forcing a silent initial step | [retain, forceSilent](../../lean/IntervalCertificates/JointHorizon.lean) |
| Theorem 1, localization and factor three | [finalSegment, realWidth](../../lean/IntervalCertificates/JointWidth.lean) |
| Theorem 1, both maxima attained simultaneously | [thinBlock](../../lean/IntervalCertificates/JointBlocks.lean) and [sharpWidth](../../lean/IntervalCertificates/JointSharp.lean) |
| Theorem 1, every intermediate count for the extremal word | Written argument on page 2, [formal witnesses for every cap from two](../../lean/IntervalCertificates/JointTerminalWitness.lean) and [exact examples](../../computations/joint-projections/check.py) |
| Theorem 2, decision at unrestricted and fixed lengths | [jointIff, stableTest](../../lean/IntervalCertificates/JointBound.lean) |
| Boolean decision for finite targets with a valid upper bound on $Q$ | [testIff](../../lean/IntervalCertificates/JointDecision.lean) |
| Section 4, classification for $k=3$ | Theorem 6 and the [finite calculation](../../computations/joint-projections/expected.json) using merged path records |
| Appendix A, persistence and counts through eight | [Python calculation](../../computations/joint-projections/growth.py) and [aggregate results](../../computations/joint-projections/growth.json) |
| Theorem 3, witness generation and counts through nine | [Prefix calculation](../../computations/joint-projections/stability.py) and [results](../../computations/joint-projections/stability.json) |
| Theorem 3, local credits, suffix substitution and sharp lower bound | [JointGrowth](../../lean/IntervalCertificates/JointGrowth.lean) |
| Feasible paths, rivals and strict visible containment | [JointTrace](../../lean/IntervalCertificates/JointTrace.lean) and [scanCorrect](../../lean/IntervalCertificates/JointTracePath.lean) |
| Exact reduction of the 35 states for all word lengths | [tagNext](../../lean/IntervalCertificates/JointReduction.lean) and [bridgeVerified](../../lean/IntervalCertificates/JointBridge.lean) |
| Exact finite layers and updates | [JointFiniteMasks](../../lean/IntervalCertificates/JointFiniteMasks.lean), [JointFiniteFree](../../lean/IntervalCertificates/JointFiniteFree.lean) and [JointFiniteAbsent](../../lean/IntervalCertificates/JointFiniteAbsent.lean) |
| Prefix extension, replacement and short cases | [JointFiniteShort](../../lean/IntervalCertificates/JointFiniteShort.lean) and [JointFiniteReplace](../../lean/IntervalCertificates/JointFiniteReplace.lean) |
| Theorem 4, pairs containing zero | [atOne, atTwo, zeroIff, zeroTargets](../../lean/IntervalCertificates/JointLengths.lean) |
| Persistence, Theorems 3 and 4 | [persistenceVerified, stableVerified, singleVerified, tailVerified, onsetIff](../../lean/IntervalCertificates/JointTriple.lean) |
| Filtered forward enumeration, deduplication and the four-pair difference | [JointCount](../../lean/IntervalCertificates/JointCount.lean) |
| Backward pruning under context coverage and entry cost conditions | [JointCountReverse](../../lean/IntervalCertificates/JointCountReverse.lean) |
| Theorem 5, executable scan, exact correction at every cap and totals at caps zero through two | [scan_spec, all_lengths, exact_total, verified_tally, counts](../../lean/IntervalCertificates/JointSmall.lean) |
| Theorem 5, fixed-length spectra and sizes at every positive length for these three caps | [fixed_length, size_eq, beyond, fixed_counts](../../lean/IntervalCertificates/JointSmallLengths.lean) |
| Theorem 6, exact scan of both starts through seven and four short exceptions | [JointNineShort](../../lean/IntervalCertificates/JointNineShort.lean) |
| Theorem 6, witnesses at eight and nine and their validity | [JointNine](../../lean/IntervalCertificates/JointNine.lean) and [JointNineSound](../../lean/IntervalCertificates/JointNineSound.lean) |
| Theorem 6, filter coverage and final cardinalities | [JointNineCover](../../lean/IntervalCertificates/JointNineCover.lean) and [JointNineExact](../../lean/IntervalCertificates/JointNineExact.lean) |
| Theorem 7, projected rows and terminal certification for general caps | [forward and reverse checks](../../lean/IntervalCertificates/JointLayers.lean) and [output_spec, keys_eq, count](../../lean/IntervalCertificates/JointLayersOutputs.lean) |
| Theorem 7, packed data and all twelve layers | [tables](../../lean/IntervalCertificates/JointLayersData.lean), [prefix](../../lean/IntervalCertificates/JointLayersPrefix.lean), [middle](../../lean/IntervalCertificates/JointLayersMiddle.lean), [late](../../lean/IntervalCertificates/JointLayersLate.lean) and [terminal checks](../../lean/IntervalCertificates/JointLayersEnd.lean) |
| Theorems 7 and 8, distinct representatives and the two final increments | [selectors](../../lean/IntervalCertificates/JointLayersIndex.lean) and [witnesses at ten and eleven](../../lean/IntervalCertificates/JointLayersTen.lean) |
| Theorems 7 and 8, fixed lengths, real membership and cardinalities at cap four | [width_filter](../../lean/IntervalCertificates/JointLayersLength.lean) and [totals, real_targets, sizes, last_iff](../../lean/IntervalCertificates/JointLayersExact.lean) |
| Theorem 9, prefix restriction and repeating bits | [high_back, commute, high_reduce, bound_reduce](../../lean/IntervalCertificates/JointTerminal.lean) and [advance_rows](../../lean/IntervalCertificates/JointTerminalRows.lean) |
| Theorem 9, candidate tables and transition checks | [steps 1–3](../../lean/IntervalCertificates/JointTerminalStart.lean), [4–6](../../lean/IntervalCertificates/JointTerminalMiddle.lean), [7–9](../../lean/IntervalCertificates/JointTerminalLate.lean), [10–12](../../lean/IntervalCertificates/JointTerminalCycle.lean) |
| Theorem 9, extension to all caps | [restart, triples](../../lean/IntervalCertificates/JointTerminalLoop.lean) and [classify](../../lean/IntervalCertificates/JointTerminalRead.lean) |
| Theorem 9, both shortest words, all lengths and real slopes | [words, attain](../../lean/IntervalCertificates/JointTerminalWitness.lean) and [both_starts, real_widths, word_widths](../../lean/IntervalCertificates/JointTerminalExact.lean) |
| Theorem 10, repeating bits and shortening prefixes | [JointShort](../../lean/IntervalCertificates/JointShort.lean), [JointShortWords](../../lean/IntervalCertificates/JointShortWords.lean) and [advance_rows, end_rule](../../lean/IntervalCertificates/JointShortTransfer.lean) |
| Theorem 10, obstruction at full width | [compare_ok](../../lean/IntervalCertificates/JointShortShadow.lean), [progress, reenter](../../lean/IntervalCertificates/JointShortBound.lean) and [forced](../../lean/IntervalCertificates/JointShortExclusion.lean) |
| Theorem 10, shortest gap family | [family](../../lean/IntervalCertificates/JointShortGap.lean), [gap_exact, gap_real](../../lean/IntervalCertificates/JointShortExclusion.lean) and [cap two](../../lean/IntervalCertificates/JointShortTwo.lean) |
| Theorem 10, arbitrary caps, both modes, real slopes, common word and sharpness | [shorten, word_width, real_width, shared, sharp, sharp_real_start](../../lean/IntervalCertificates/JointShortExact.lean) |
| Theorem 11, two runs, closed projections and distinct pairs | [twoRuns, adjacent, separates, other](../../lean/IntervalCertificates/JointEarlyWords.lean) |
| Theorem 11, coverage and first length conditional on the terminal comparison | [splitRows, origin, fitsLong, viaComparison, firstLength](../../lean/IntervalCertificates/JointEarlyReduction.lean) |

The [additional checks](../../computations/joint-projections/shortening.py) establish the early absent-start counts at cap two and test simultaneous witnesses for unrestricted outputs through length seven. The general width theorem and its sharpness claims above have Lean proofs apart from the early absent-start enumeration at cap two.

In the nested namespace `Growth`, `cannotStartEarlier` gives the lower bound. `stableVerified` applies `stableAtTriple` after proving the correspondence with the original trajectories and all four finite comparisons. The proof checks the coverage of each layer and every witness in Lean. It uses full natural-number updates when a payment could move a count outside the stored byte.

The Lean theorems prove the filtered forward recurrence and the identity between its output keys and the attainable pairs. Lean also evaluates the cases in Theorems 5 through 8, proves the unbounded classification in Theorem 9 and justifies the abstract pruning rule for backward counting. The [separate calculation](../../computations/joint-projections/small.py) compares the two directions and checks witnesses. The backward graph instantiation, Python execution and numerical totals above cap four remain computational checks. The cost of the decision procedure remains open.

## Citation

Gürcan, Melikhan (2026). *Joint prescription of all and minimal support counts*. Research draft, Dizzy Audio Yazılım A.Ş., 21 December 2026. Include the revision identifier used.

Build the PDF with two passes of pdfLaTeX on `paper.tex` with the AMS packages, geometry, booktabs and TikZ available.
