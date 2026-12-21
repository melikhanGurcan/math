# Simultaneous count sets for all and minimal supports

[Research draft](../../preprints/joint-projections/paper.pdf) · [Proof map](../../preprints/joint-projections/) · [Calculation](check.py) · [Reference output](expected.json)

From this directory, run either command with Python 3.11 or later.

~~~sh
python3 -IB check.py | diff -u expected.json -
python3 -IBO check.py | diff -u expected.json -
~~~

The program uses the standard library and imports the state transitions and labels from [the support-language calculation](../support-languages/check.py). All inputs are synthetic. The output is deterministic. The earlier calculation describes the seven slope digits, the six states and the four visible labels.

## What is enumerated

The question is which pairs of extra-row count sets can arise on a single input. The first set uses all supports. The second uses only supports containing no proper feasible support. We bound every member of the second set by three and leave the first set unrestricted. The [finite test](../../lean/IntervalCertificates/JointBound.lean) covers all positive lengths by testing unrestricted words of lengths 1 to 11 and absent-start words of length 9. The output includes all forty pairs.

For example, the pair `all = [2,3,4]`, `minimal = [2]` first occurs at `5316`. Requiring `all = [2,3,4,5]` with the same minimal set is impossible at any length. The [width bound](../../lean/IntervalCertificates/JointWidth.lean) alone gives an upper limit of six.

## How the calculation works

1. Each candidate trajectory has a state, a payment count and a set of rival trajectories. Each rival is summarized by its state and a flag indicating whether its visible support is already strictly smaller. Starting labels and all subsequent observations must be subsets of the candidate's. The subset test uses pair labels and payment bits, without comparing hidden ratios.
2. Every feasible next step of the candidate induces a new rival set. Retain all compatible rival steps and set the flag if any observed label is lost. A proper subset cannot become equal by adding labels at later positions.
3. Store possible payment counts together as a bit mask for each candidate state and rival set. A payment shifts the mask by one. Identical destination keys combine by bitwise union. Equal records for two words admit exactly the same future updates, so only the first word is kept.
4. At termination a candidate contributes to the first set if its pair is present. It contributes to the second precisely when no rival has both a present pair and a strict flag. This last condition excludes the all-zero rival.
5. Direct enumeration checks the subset comparison on 2,800 words of lengths one through four. This cross-check shares the geometric transition rule. The program also checks the extremal words for $1\le k\le40$.

## Output

Each entry of `free_layers` or `absent_layers` gives the word length, the number of distinct records for entire words and the number of projection pairs meeting the bound. The absent-start sweep only contributes its final layer to the classification.

Each row in `pairs` gives both sets, a shortest witness and a length-twelve witness when available. The latter prepends `020` to the corresponding absent-start word. For any longer length insert the required number of zero digits after that prefix. A null length-twelve witness means no realization at length twelve or above. All witness digits are slope cells. To recover one real input use representatives $-2,-1,-1/2,0,1/2,1,2$ in digit order.

## Counting through eight

[Extended calculation](growth.py) · [Counts and first occurrences](growth.json) · [Written argument, page 5](../../preprints/joint-projections/paper.pdf)

The second calculation bounds the minimal counts by $k$ for each $1\le k\le 8$. At eight it finds 5,949 pairs over all positive lengths. Exactly 5,945 occur at every length from 24 onwards. The appendix also proves that each attainable pair with zero absent from the all-support count set occurs at every length from its own first appearance onwards, without any bound on the minimal counts. The four exceptions contain zero and can occur only at lengths one or two.

~~~sh
python3 -IB growth.py | diff -u growth.json -
python3 -IB growth.py --witnesses > witnesses.json
~~~

The first command checks the results. The optional second command exports witnesses. Allow about 450 MiB of memory for each run. The program reads the earlier table to compare all forty pairs at three and their shortest lengths.

1. The original transitions generate 35 states. Remove states without an accepting continuation and refine the partition by acceptance and by successor classes for each digit and payment bit. This yields five classes for all supports and six for minimal supports. In each calculation one class has a constant mask of one.
2. The program checks the formulas for the other nine masks against the partition. Each input class receives a distinct even bit position within its calculation. Payment shifts by one, so each class and payment choice leaves a separate bit. Both implementations combine these contributions by union. Agreement on these bits checks each contribution to every destination.
3. To check persistence, first keep full count masks. At each length from one through eight, compute the record set directly and compare it with the result of projecting every original record to the classes. Their sizes appear in `full_records_by_length`. All 1,351 records at length seven occur among the 2,846 records at length eight. Applying all transitions preserves this inclusion at every subsequent step. Comparing the short output sets directly gives just the four exceptions lost from length two to three.
4. An overflow marker replaces a mask containing any count above 24 for all supports or eight for minimal supports. Union preserves overflow, and no transition reduces a count. The width bound excludes an accepting overflow for all supports whenever every accepted minimal count is at most eight.
5. Breadth-first search retains one shortest word per record. The unrestricted search covers lengths 1 through 26. The absent-start search covers lengths 0 through 24 because leading zeros preserve the absent start. The earlier procedure with unrestricted masks then checks 21,087 witnesses, including witnesses for the intervening lengths before the prefix construction applies.

In each row of `counts`, the first entry of `first_occurrences` counts pairs first realized at length one, the second at length two, and so on. Each witness row is `[p,q,u,extra,v]`. Bits set in `p` and `q` give the two count sets, with bit zero representing count zero. The shortest positive witness is `u`. When `v` is a string, it is a shortest absent-start word, possibly empty. The word `020` followed by `v` realizes the pair, and inserting zeros between those parts gives all longer lengths. The array `extra` gives a word for each strictly intermediate length in increasing order. A null `v` denotes an exceptional pair. The SHA-256 value `witness_digest` covers the compact JSON output without the final newline.

## The exact stabilization length

[Prefix calculation](stability.py) · [Reference output](stability.json) · [Formal deductions](../../lean/IntervalCertificates/JointGrowth.lean) · [Theorem 3, page 6](../../preprints/joint-projections/paper.pdf)

For any integer $k\ge1$, all pairs attainable under the cap on minimal counts are the same at each unrestricted length $m\ge3k$. The pair with an all-support count of $3k$ in Theorem 1 requires at least that length. At nine the persistent count is 15,694. The four additional pairs that contain zero appear only on short chains.

~~~sh
python3 -IB stability.py | diff -u stability.json -
python3 -IB stability.py --witnesses > prefixes.json
~~~

The proof uses fixed finite tables independent of the chosen bound. The optional output lists extension and replacement witnesses. Each extension is a pair of words of lengths seven and eight reaching the same full record. Each replacement lists the live coordinate indices, the seven-digit absent-start input and a seven-digit unrestricted witness. Equality is required only on the listed indices. The hashes cover sorted arrays in compact JSON without a trailing newline.

### How the prefix test works

Index the masks from zero through eight in the order returned by `growth.py`. The ordinary classes have indices 0 through 3, the minimal classes 4 through 8. Each automaton also has a constant contribution from absence. The nine masks initially have bit zero set for indices 0 through 6 in the unrestricted case and are empty in the absent-start case. At termination all indices contribute to their respective output except 5.

1. Trace the accepting classes backwards under each digit, retaining an incoming index if either payment choice works. The five subsets reached by this recursion appear in `cases`. Two records agreeing on the indices read by a suffix give the same result after that suffix. Each digit transition is read from the nine distinct even bit positions in a test record. The constant contribution from absence uses bit 1. For input index $i$, bits $2+2i$ and $3+2i$ represent costs zero and one. These give the rows of `Growth.codes`.
2. The minimal classes have allowances $(2,1,0,1,1)$. A live minimal class at depth $r$ carrying a count $c$ must satisfy $3c\le r+a_i$ on every successful word of length $3k$ with minimal counts bounded by $k$. The formula follows by summing the edge inequalities along an accepting continuation. At depth seven the test leaves 4,745 combinations of a record and a live set. The projected restrictions number 222 across the five sets.
3. The four finite checks in the formal statement are `early` (no loss of zero-free pairs on short unrestricted layers), `extension` (all 1,351 records at length seven occur at eight), `little` (the unrestricted mode reproduces every capped absent-start pair at lengths three and six with respective bounds one and two), and `replacement` (all 4,745 surviving restrictions have unrestricted witnesses). The first test is part of `growth.validate`, called before generating the replacements. The [Lean proof of the correspondence](../../lean/IntervalCertificates/JointBridge.lean) checks the rival construction against the nine-coordinate update for arbitrary lengths. The [stabilization theorem](../../lean/IntervalCertificates/JointTriple.lean) discharges the four finite checks as well. The enumeration totals and the Python implementation remain separate from those proofs.
4. The separate counting pass stores records indexed by a live set at each depth. For each desired destination live set and digit, use the predecessor set for that digit, update, erase coordinates outside the destination set, and apply the allowance check. Skipping coordinates cannot suppress a contribution to any retained destination. Every retained record is realized by an actual prefix, by induction. For each successful whole word the live set of its actual suffix is one of the five, and its record survives by the necessary inequality. Read the terminal set at depths $3,6,\ldots,27$. In `counts`, each digest covers the sorted compact JSON array of persistent mask pairs. The total adds three exceptional pairs for $k=1$ and four for larger $k$.

The optional `--bound` controls the counting pass from one through ten. The proof of the length threshold itself uses no such limit.

## Checking the original states

Run `python3 -IB raw.py` in this directory and compare with [raw.txt](raw.txt). This calculation reuses the original 35-state transitions from [check.py](check.py). It bypasses partition refinement, the nine-coordinate update and the live-set formulas. For each of the two final tests, pull its accepting set back through every sequence of payment bits for a given suffix. Keep the two families of nonempty preimages together. Closing under prepending digits produces 367 contexts using 20 distinct tests. A prefix agrees on one test when the unions of its count sets on that test agree. For a fixed suffix and payment sequence the same shift is added to either union, hence matching all the tests of a context suffices.

The program checks the short layers, extensions of all 2,702 length-seven unrestricted records by signatures and 1,492,956 combinations of absent records with backward contexts. It finds an unrestricted replacement for each of the 185,182 combinations surviving the height test. This is a second implementation of the finite part using the same underlying graph.

## A separate count from the right endpoint

[Right-to-left calculation](reverse.py) · [Short run](reverse.json) · [Full run](reverse-full.json) · [Appendix D](../../preprints/joint-projections/paper.pdf)

The second enumeration starts with the nonempty rightmost pair and reads the slope digits in reverse. It uses only the Python standard library. Neither the forward tables nor any of the other programs in this repository supply inputs.

~~~sh
python3 -IB reverse.py | diff -u reverse.json -
python3 -IB reverse.py --full | diff -u reverse-full.json -
python3 -IB reverse.py --full --pairs > pairs.json
~~~

The quick run imposes a minimal count cap of three. The full run uses nine and can take several minutes. The optional third invocation exports the distinct persistent mask pairs as a sorted array. Its compact JSON encoding, without a trailing newline, supplies the digest. Compare it with the row of the same cap in [the forward calculation](stability.json).

| Cap | Length | Distinct final records | Persistent pairs | Total pairs |
|---|---:|---:|---:|---:|
| 3 | 9 | 141 | 36 | 40 |
| 9 | 27 | 62,773 | 15,694 | 15,698 |

The two full calculations share the six-cell geometric model, the stabilization theorem and the convention for encoding output sets. They process observations in opposite orders and derive different state graphs. Agreement of digests checks the serialized results computationally. It supplies no proof of exhaustive enumeration.

### Construction and checks

1. Work in coordinates scaled by four. An active cell undergoes a shift by two on a free step. For a paid step the new coordinate is a strict convex combination of the shifted coordinate with $2(1-t)$. A degenerate interval is a point. Nondegenerate intervals have open ends. If the pair is absent, a free step stays absent and a paid step lands at the point $2(1-t)$. The code intersects this image with each next active cell. This gives the same model as the forward calculation, implemented through interval intersection.
2. Fix a visible sequence from the right. A state records the cells from which an exactly matching suffix can start, and for the minimal test also the cells from which a strictly contained suffix can start. When a payment and a pair label are prepended, the second set accepts either a strict loss now or a previous strict loss with contained new observations. At the end the absent initial cell must be in the first set and, under the minimal test, outside the second. The graphs have 7 and 20 states before trimming. Each has 7 states with a path to acceptance.
3. The two machines carry 14 masks in total. In each component bit $a$ records that some path paid $a$ times. A distinct even bit identifies each incoming component during a test of all seven union-and-shift formulas. Every edge then deposits a distinct bit for its source and payment. A second check enumerates visible supports directly on 2,801 absent-start words of lengths zero through four and tests strict containment.
4. Pull both final states back through any remaining digit sequence to identify its input coordinates. Closure under all digits gives 19 contexts. The accepting minimal state has a free loop for every digit. Once it contains a count greater than the cap no completion can succeed. Any other minimal state entering it must eventually pay. A count at least the cap in such a state therefore blocks every context reading it. Keep coordinates read by some unblocked context. At the others clear ordinary masks and set minimal masks to the singleton containing the cap. Every formerly blocked context still reads at least one of its original flags. Every unblocked context reads only unmodified coordinates.
5. Each row of `layers` lists the number of distinct records after pruning and the number of distinct output pairs. At the target length $3\max(1,k)$ the latter counts persistent pairs by Theorems 3 and 4. Both command-line runs add four short exceptions. The general correction appears below.

### Formal scope

[JointCount](../../lean/IntervalCertificates/JointCount.lean) proves soundness and completeness of the forward recurrence with live-coordinate projection and the credit filter. Taking two finite images first identifies identical records, then identical outputs. The map from paired masks to paired count sets is injective. For every cap of at least two, the spectrum over all positive lengths has four more elements than the filtered output set at the first stable length.

[JointCountReverse](../../lean/IntervalCertificates/JointCountReverse.lean) proves that the flag replacement rule preserves capped answers for any completion covered by the contexts, assuming positive entry costs from the flagged coordinates. The graph construction checks these conditions computationally. The Lean results do not formally evaluate either Python program or certify the numerical table above.

## Exact counts at caps zero, one and two

[Appendix E](../../preprints/joint-projections/paper.pdf) · [Cross-check](small.py) · [Witness table](small.json)

~~~sh
python3 -IB small.py | diff -u small.json -
python3 -IBO small.py | diff -u small.json -
~~~

The untrimmed forward calculation enumerates unrestricted and absent-start records up to length six. At the first stable length for each cap, the two output sets must agree with the reverse enumeration, pair by pair. The extra pairs at lengths one and two have maxima $0,1,1,2$ in their minimal counts. Thus `run(k)` in [reverse.py](reverse.py) adds one at cap zero, three at cap one and four from cap two onwards. This corrects the previous use of four for every cap when calling the function directly. The command-line cases at three and nine are unchanged.

In each `witnesses` row the first two integers are masks for $P,Q$, with bit $i$ marking membership of $i$. Then come a shortest unrestricted word and an absent-start word at the first stable length. Direct enumeration of visible supports checks each witness, each short exception and both starting conditions for all 399 words of lengths one through three. The test rejects negative, Boolean and fractional caps.

### Running the Lean scan

After building the Lean project, run this from [its directory](../../lean/).

~~~sh
lake env lean --stdin <<'LEAN'
import IntervalCertificates.JointSmallLengths
open IntervalCertificates.Pentagons.Projection.Joint.Growth
open FiniteMasks Counting.Small
#eval [tally a3 0, tally a3 1, tally a6 2]
#eval [tally b3 0, tally b3 1, tally b6 2]
#eval [Lengths.series 0, Lengths.series 1, Lengths.series 2]
#eval scan a3 1
#print axioms Counting.Small.counts
#print axioms Counting.Small.Lengths.fixed_counts
LEAN
~~~

Both lists of totals give `[2, 7, 16]`. Each series lists the numbers of distinct pairs at lengths one through six. The sixth entry applies at every later length for these caps. At cap one the persistent masks are `[(0, 0), (2, 2), (6, 2), (14, 2)]`. In particular `(0, 0)` means two empty sets. The short pair in which both sets contain just zero has masks `(1, 1)`.

The commands display the values. The kernel checks the set equalities and counts in [JointSmall](../../lean/IntervalCertificates/JointSmall.lean) and [JointSmallLengths](../../lean/IntervalCertificates/JointSmallLengths.lean). For any layer certified at the first stable length, `verified_tally` identifies the computed number with the cardinality of the catalogue. Theorems `all_lengths` and `fixed_length` relate membership to the original real-input predicate in both directions.

## Shortest witnesses at cap three

[Calculation](nine.py) · [Reference output](nine.json)

~~~sh
python3 -IB nine.py | diff -u nine.json -
python3 -IBO nine.py | diff -u nine.json -
~~~

The mask pair `(P,Q)` records all counts and the counts of minimal supports. A set contains count `j` exactly when bit `j` is set. The cap restricts only the second mask, to `Q < 16`. Each length uses the complete nine-coordinate forward records from [growth.py](growth.py). The cap applies when reading a layer, before reporting the distinct keys, and never erases a prefix.

| Length | Free keys | Absent keys | Free records | Absent records | Reverse absent records |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 2 | 4 | 5 | 4 |
| 2 | 4 | 5 | 13 | 19 | 19 |
| 3 | 7 | 11 | 32 | 76 | 67 |
| 4 | 14 | 16 | 90 | 231 | 223 |
| 5 | 20 | 23 | 244 | 532 | 651 |
| 6 | 24 | 29 | 608 | 1,112 | 1,645 |
| 7 | 34 | 34 | 1,351 | 2,317 | 4,295 |
| 8 | 35 | 35 | 2,846 | 4,829 | 10,399 |
| 9 | 36 | 36 | 6,029 | 9,916 | 23,779 |

Each complete record determines all continuations. Visiting prefixes in dictionary order and digits in increasing order therefore keeps the least word for each record, and visiting layers by length gives a shortest word for every key. The `witnesses` rows are `[P,Q,free,absent]`. The `transient` rows give `[P,Q,free]` for the four keys from lengths one and two. Keep leading zeros. The program materializes the visible supports of all 76 reported words and tests them for proper subsets using [check.py](check.py) for free starts and [reverse.py](reverse.py) for absent starts.

Among the layers tested, the absent sets increase strictly. The free sets increase strictly from length three. Both starts give the same sets at seven, eight and nine. The only arrival at eight is `(510,14)` with word `31631631`. At nine it is `(1022,14)` with word `531631631`. These have all counts one through eight and one through nine respectively, with minimal counts one through three. The four transient keys are disjoint from the 36 persistent keys.

A separate, untrimmed sweep from the right compares the exact absent-start key sets at all nine lengths. The reduced reverse calculation at cap three checks the final set again. The extension to later lengths uses the [stabilization proof](../../lean/IntervalCertificates/JointTriple.lean).

## Projected tables and the final arrivals at cap four

[Appendix G](../../preprints/joint-projections/paper.pdf) · [Calculation](twelve.py) · [Witnesses](twelve.json)

~~~sh
python3 -IB twelve.py | diff -u twelve.json -
python3 -IBO twelve.py | diff -u twelve.json -
~~~

Run inside this directory with the [Lean sources](../../lean/IntervalCertificates/) in their repository location. The program reads the data declarations as text and works without a Lean installation. The pair of masks $(p,q)$ passes the cap when $q<32$. The all-support counts fit a length $m$ when $p<2^{m+1}$.

| Start | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Unrestricted | 1 | 4 | 7 | 16 | 26 | 39 | 60 | 84 | 96 | 103 | 104 | 105 |
| Absent | 2 | 5 | 11 | 21 | 34 | 55 | 73 | 86 | 96 | 103 | 104 | 105 |

### Reading the certificate

Each row of `projected` gives the numbers of outgoing checks, rejected transitions and stored destination rows at one depth. The totals in `checks` are 15,046, 5,151 and 3,782. They count work on the selected filters only. The forward calculation uses all five filters through ten, filters 1 and 3 at eleven, then filter 2 at twelve. Their numbering follows Appendix B, starting at zero.

1. Decode the [tables](../../lean/IntervalCertificates/JointLayersData.lean) with 13 bits per entry, least significant first. For a destination filter and digit, every source row names a destination index or identifies a violating live coordinate by its residue modulo nine. For the opposite check each stored row gives a code $7i+d$ for its source index and digit.
2. Decode the [output selectors](../../lean/IntervalCertificates/JointLayersIndex.lean) with ten bits per entry. One selector chooses 105 representatives. The other assigns each of the 793 terminal rows to an output. Check distinctness, inclusion in the cap and the inverse assignment. Four in-memory alterations test rejection of an invalid violation claim, a missing source and two out-of-range selector indices.
3. Regenerate the packed fields from scratch using the recurrence in [growth.py](growth.py). Decode the [witnesses at ten and eleven](../../lean/IntervalCertificates/JointLayersTen.lean) as length-seven row indices followed by three or four base-seven digits. Check the corresponding outputs in each mode.
4. Compute every untrimmed forward record through twelve. The last layers have 50,084 unrestricted and 76,885 absent-start records. Their sets of capped outputs agree with the certificate and the [reverse calculation](reverse.py). The sets for both starts also agree at nine, ten and eleven.

### Witnesses and limits

The `witnesses` rows have the format `[p,q,unrestricted,absent]` with shortest words in each mode. The four `short` rows contain only the unrestricted word. Keep leading zeros. The program enumerates the visible supports of all 214 words, ordering supports by cardinality so that each strict subset precedes its supersets. The fields `visible` and `absent_visible` sum all and minimal support counts across the respective words.

Among the 105 persistent keys, restricting the first mask by length gives the exact sets at ten, eleven and twelve. At nine it allows three extra keys, recorded in `early_exceptions`. This failure at nine is computational. The [formal proof](../../lean/IntervalCertificates/JointLayersExact.lean) establishes the criterion for every length from ten onwards, the exact counts and the first occurrence of the final pair. The 109 unrestricted keys over all lengths include the four short exceptions.

After building the [Lean project](../../lean/), run the following from that directory.

~~~sh
lake env lean --stdin <<'LEAN'
import IntervalCertificates.JointLayersExact
open IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting
open Layers.Four
#eval (keep 10).length
#eval (keep 11).length
#eval persistent.length
#eval persistent.length + Small.extras 4
#eval persistent.drop 103
#print axioms Layers.Four.totals
#print axioms Layers.Four.sizes
LEAN
~~~

The numerical outputs are `103`, `104`, `105`, `109` and `[(4094, 30), (8190, 30)]`. The last two commands show the dependencies of the proofs.

## Rigidity at the largest two counts

[Theorem 9, Appendix H](../../preprints/joint-projections/paper.pdf) · [Reconstruction](terminal.py) · [Checks](terminal.json) · [Formal statement](../../lean/IntervalCertificates/JointTerminalExact.lean)

For any integer $k\ge2$, suppose the minimal counts are bounded by $k$. If any count on all supports reaches $3k-1$, both count sets are positive integer intervals. The maximal minimal count equals $k$. The largest all-support count is either $3k-1$ or $3k$, and the pair first appears at exactly that length.

~~~sh
python3 -IB terminal.py | diff -u terminal.json -
python3 -IBO terminal.py | diff -u terminal.json -
~~~

Run from this directory with the repository layout intact. The program reads the Lean arrays as text. It starts from the 35 states of [check.py](check.py) and computes live classes, weighted transitions, the five filters and the remaining free-step allowances. It compares the arrays with [JointGrowth](../../lean/IntervalCertificates/JointGrowth.lean), then reconstructs each row list in the four data modules from the transitions. No external package is required.

Each row of `attempts_low_excess_kept_sizes` gives the transition count, the rejections for low all-support counts, the remaining rejections for excess minimal counts, the number of retained edges and the numbers of distinct destination rows in each filter. At depth one, absence can still contribute to a qualifying path. At depth two and later an accepted path paying on all but at most one position must already have paid.

The reconstruction tests 722 edges through depth twelve. The last three layers account for 124 of them. For these edges the source has equal bits 2 and 3 on every coordinate, which allows one to repeat bit 3 while commuting with the updates. The insertion has three times as many positions in the first projection. The [formal induction](../../lean/IntervalCertificates/JointTerminalLoop.lean) checks that the twelfth layer can restart from the ninth. It proves coverage for arbitrary caps. The program separately checks the cycle through cap 64.

The [witness proof](../../lean/IntervalCertificates/JointTerminalWitness.lean) treats both shortest word families for all $k\ge2$. The program checks 252 word and start combinations at caps 2 through 64 using the unmerged states. For caps 2 through 4 it also enumerates visible supports directly. Five controls test the consequences of charging the first digit, reading a rejected coordinate, using a nonflat source, deleting a required row and inserting the wrong number of bits.

## Shortening a word by two positions

[Theorem 10, Appendix I](../../preprints/joint-projections/paper.pdf) · [Reconstruction](shortening.py) · [Checks](shortening.json) · [Formal statement](../../lean/IntervalCertificates/JointShortExact.lean)

Given a cap $k\ge2$, take the stable pairs at length $3k$. At any length $m\ge3k-2$ keep exactly the pairs with every count in $P$ at most $m$. At $m=3k-2$ a single word for each retained pair works with both initial conventions.

~~~sh
python3 -IB shortening.py | diff -u shortening.json -
python3 -IBO shortening.py | diff -u shortening.json -
~~~

Run in this directory with the Lean sources present. The standard library suffices. The checks use the 35-state construction via [terminal.py](terminal.py). They parse the supplied tables of residual rows and words from the Lean files, reconstruct both sets of transitions and replay each word. The transition calculations and the Lean verification share the certificate data.

| Field in the results | How to read one row |
|---|---|
| `shortening_attempts_excess_exits_sizes` | Transitions, excess minimal count, distinct rows matched by shorter words, residual sizes for the five filters |
| `final_exit_and_high_counts` | Remaining output pairs handled by a terminal match, pairs exceeding the target width |
| `lower_attempts_not_full_excess_sizes` | Transitions, missing full count, excess minimal count, residual sizes |
| `joint_free_equal_freeOutputs_equalOutputs` | Paired rows, unrestricted rows, identical rows for both starts, unrestricted output pairs, output pairs from identical rows |
| `cap_two_free_absent` | Counts in the unrestricted and absent modes under cap two, starting at length one |

**Upper bound.** In 4,509 transitions through depth 19 the program checks 292 shorter prefixes and 24 additional terminal matches. The residuals at 19 fit inside the expanded lists from 16. Each repeatable word has a three-digit block that repeats bit 4 once in the minimal projection and three times in the other. [Lean](../../lean/IntervalCertificates/JointShortWords.lean) proves why the block can be iterated arbitrarily often.

**Sharpness.** A second scan uses 1,981 transitions through depth nine. It tracks low counts and the full count in the first projection, together with a subset of the high minimal counts. Depth nine reproduces the rows at six after shifting the full and minimal counts. The [obstruction](../../lean/IntervalCertificates/JointShortExclusion.lean) rules out a missing count two at full width $3k-3$ for every $k\ge3$. The program replays the [word family](../../lean/IntervalCertificates/JointShortGap.lean) in the unmerged states at caps 3 through 64 for both starts, and enumerates visible supports directly at caps 3 and 4. Five altered inputs test rejection of a wrong length, a short block, an incorrect block action, inconsistent starts and an out-of-range digit.

**Additional finite comparisons.** A paired scan keeps both start rows for every digit string, merging only identical pairs of rows. From lengths three through seven every unrestricted output has a representative with identical rows. At length seven all 1,351 unrestricted rows have one. Replacing just the first seven digits therefore gives a common word for each unrestricted output at every longer length. At cap two the scan compares actual sets against the width restriction through length six, including the exceptional absent start. These two extra calculations are separate from the general Lean proof.

## The first failure of width

[Theorem 11, Appendix J](../../preprints/joint-projections/paper.pdf) · [Finite language check](early.py) · [Results](early.json) · [Words](../../lean/IntervalCertificates/JointEarlyWords.lean) · [Reduction](../../lean/IntervalCertificates/JointEarlyReduction.lean)

Let $m=3k-3$ and $k\ge4$. Of the stable pairs with every first count at most $m$, exactly $k-1$ fail at length $m$, identically for both starts. Every failure has width $m$ or $m-1$. Exactly $k$ more stable pairs have width $m+1$. The increase from $m$ to $m+1$ is therefore $2k-1$.

~~~sh
python3 -IB early.py | diff -u early.json -
python3 -IBO early.py | diff -u early.json -
~~~

Run here with the repository layout intact. Only the Python standard library is required. The program obtains the 35-state transitions and the live-class construction through [shortening.py](shortening.py) and [terminal.py](terminal.py). It rebuilds all automata in memory. No stored automaton or result file is used as an input.

**How the calculation reaches every cap.** Clock $h$ compares lengths $h-2$ and $h-3$. Each of the five filters carries a short list and a list of residual long rows. At $h=13$ the two short lists agree across starts. Subsequent short steps require a live all-support count at least $h-6$. On the long side remove any row that the short lists match on the filter. The removed rows have witnesses from both modes after every continuation. The retained short lists cover all final counts within three of the short length.

For $h=3b+p$, encode each row in $b+1$ symbols. Each symbol records the next three bits per all-support coordinate and the next bit per minimal coordinate. The function `fit` uses samples at $5\le b\le13$ to propose deterministic automata. Three tests certify the relevant language identities.

1. `base_test` checks every accepted string of length at most six at phase zero against the exact lists at clock 15.
2. `closure` uses the one-digit images of the predecessor automata, the live credit test, the short width requirement and residual subtraction. A product search checks both directions of the recurrence. Into phase zero, strings of length at most six are handled by the base. The other two phases have no length restriction. Equality at each clock follows by induction.
3. `final_language` projects onto the two unions. It checks the complete catalogue at widths $m-1,m,m+1$ and the residual difference after excluding widths above $m$. The difference test covers **every lower width**, including empty $P$. The target tracks the first and last fields of the first projection, the locations of low holes in the second, the number and adjacency of holes and the last bit before padding.

| Result field | Meaning |
|---|---|
| `base_short_residual_sizes` | Five short list sizes then five residual sizes at clock 15 |
| `kind_phase_filter_candidate_image_product` | List kind (0 short, 1 residual), phase, filter, candidate state count, determinized image size and reachable product size |
| `state_totals` | Sums over the 30 checks, namely 2,200 candidate, 9,119 image and 20,344 product states |
| `projected_short_residual_product` | 119 short states, 56 residual states and 12,428 product states in the output test |
| `cap_eligible_absent_free_missing_absent_missing_free` | Cap, eligible count, two attainable counts, then both sets of missing mask pairs |
| `word_starts_visible` | 546 word and start combinations replayed in the 35 original states at caps 4 through 24, including six directly enumerated visible-support checks at cap four |
| `altered_cases_rejected` | A removed base word, a spurious accepting state and a wrong rule excluding simultaneous holes at one and three |

Full scans at caps 3, 4 and 5 bypass the width filter and residual subtraction. These give 29 and 24 attainable pairs at cap three, 96 in either mode at four and 286 in either mode at five. The small scans share the weighted transitions with the main calculation. Lean proves the word construction, preservation of matching under continuation, coverage of retained high counts and the reduction to the terminal comparison. The language tests and their implementation are outside the Lean proof.
