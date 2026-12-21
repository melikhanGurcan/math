# Local capacities with installed sites and permitted pairs

The [paper](../../preprints/masked-capacity/) gives the mathematical rules and their scope. This directory uses exact integer arithmetic with the Python standard library. Run these commands here with Python 3.11 or later.

~~~sh
python3 -IB check.py > result.json
cmp result.json expected.json
python3 -IB check.py --full > extended.json
cmp extended.json full.json
~~~

The first run is part of the collection-wide table check. The second expands the target and cap tests on four labels and adds two ten-label checks by inclusion and exclusion. The files are deterministic. They do not report execution times.

## A query

In a Python session started in this directory, the following example gives the capacity of a group when all pairs of six labels are permitted and none are installed.

~~~python
from solver import Instance, Profiles, search, verify

x = Instance(n=6, t=4, d=3, s=10, target=frozenset({6, 7}),
             installed=0, allowed=32767)
table = Profiles(x)
graph, crossing, holes = table.query(x)
print(graph.bit_count(), crossing, holes)  # 4 7 [5, 8]
proof, statistics = search(x)
print(verify(x, proof))                    # 4
print(verify(x, [graph, proof[1]]))        # 4
~~~

Edge bit zero denotes pair (0,1), followed by all unordered pairs in lexicographic order. The same masks can be used with different queries. The sparse table indexes the allowed number of incident labels. The other table indexes the permitted matching size. The quorum is `t`, the drop budget is `d`, and the required number of hits is their sum. The final total `s` counts all groups. A local capacity may exceed it. The query returns a graph mask, a crossing position and the selected gaps. A crossing past the available range is allowed. An infeasible group gives `None` for the graph. An empty selected graph is represented by the integer zero. In profile size lists, −1 indicates no eligible graph.

## What each computation checks

- `solver.py` builds the two label profiles by partitioning subsets, maintaining the compulsory-edge restriction. It returns a graph of maximum safe size by trimming only optional edges. The separate search starts with two greedy insertion orders and then branches on unsafe subgraphs. A leaf records a size bound, an impossible mandatory graph or a packing of conflicts with pairwise disjoint optional edges. A branch records an unsafe witness and all children in increasing order of the omitted edge. The checker recomputes the interval predicate. Search and checker share the matching routine. The six-label example named `six` includes its full proof tree.
- `partitions.py` independently computes the matching-limited sizes by inclusion and exclusion. It counts ordered partitions, using an extra index to enforce all compulsory edges. Its output is a list of capacities. It does not produce a maximizing graph.
- `check.py` also tries possible sets of full pairs and numbers of single arrivals directly. This route uses neither the matching routine in the search nor the profile recurrence. For every labelled pair of masks on two through four labels, it compares both profile tables with direct enumeration. This includes cases with no installed edges and cases with every allowed edge already installed.

Both runs cover every quorum from two to the label count and all drop budgets from zero through two. On two and three labels, and on four labels in the extended run, the cap varies from zero through the number of allowed edges plus the drop budget plus one. Targets run over all subsets of the integers between half the required hits rounded up and the smaller of the cap and the allowed edge count plus the drop budget. Outside that interval a count has no effect. In the short run on four labels, the cap equals the allowed edge count plus the drop budget, and the target equals the contribution of the installed graph at that cap.

The small certificate checks cover the entire two- and three-label sets. For four labels they use the short run's cap and target with drop budget two. The checker rejects 15 deliberate mutations, including missing branches, reused optional edges and failed lower witnesses. The larger examples use complete and irregular masks. A recorded edge candidate count is the number of subsets a full enumeration would visit. A block split is a trial first block before compulsory-edge pruning. The operations have different costs.

These checks use synthetic local inputs. Some have no physical joint realization. The stored proof trees are mathematical examples. Use trusted data and suitable resource limits, since the integer tables and recursive search can be large.

## Partition witnesses and a separate reader

The checks for Sections 8–11 of the paper use the same small queries. Run them here.

~~~sh
python3 -IB certificates.py > repeated.json
cmp repeated.json certificates.json
python3 -IBO certificates.py > optimized.json
cmp optimized.json certificates.json
python3 -IB certificates.py --full > repeated-full.json
cmp repeated-full.json certificates-full.json
~~~

Try this in a Python session in this directory. The six-label instance now has seven sites in total.

~~~python
from solver import Instance
from potential import Partitions
from frontier import advance
from reader import Reader

x = Instance(6, 4, 3, 7, frozenset({6, 7}), 0, 32767)
proof = Partitions(x).issue(x)
print(Reader(x).verify(x, proof), len(proof[1]))  # 5 28
graph, records, stats = advance(x, 1)
print(graph.bit_count(), stats["trials"])         # 5 71
graph, records, stats = advance(x, 1, 6)
print(graph, records == proof[1])                 # None True
~~~

- `potential.py` keeps the best internal edge count and a first block for each attainable exact charge. It scans every relevant forbidden count and reconstructs a graph and any required partition. This producer uses an exponential subset table.
- `frontier.py` sweeps a single matching limit `j` using just the states it visits. Without a threshold, `advance` returns a maximizing graph and the full prefix scores. With threshold `m`, it drops prefixes that cannot reach `m` even with all remaining permitted edges, and clips scores at `m`. In this mode a returned graph need only meet the threshold. In either mode `None` means no qualifying graph. The statistics give the actual number of first-block trials, the exact worst case before threshold pruning (`maximum`, Theorem 4), and an upper bound (`bound`) obtained by counting marked subsets separately for each charge and each number of skipped and chosen labels.
- `reader.py` checks a certificate against the supplied validated instance. It has no solver imports. It scans sets of `t-1` labels for the incident-label test unless the complete graph on those labels already has too few edges. It then checks local score inequalities for one matching limit when required. It uses no matching algorithm. The label scan may itself be exponential. The reader returns the capacity or `None` for certified infeasibility. Invalid proofs raise `ValueError`.

A JSON proof is `[lower, records]`. The lower witness is `null` for infeasibility or `[edge_mask, cut]`. A cut, when required, is `[separator_mask, block_masks]`, otherwise `null`. The blocks partition the labels outside the separator. Each upper record is `[remaining_mask, exact_charge, score]`. All masks except the edge mask use bit `i` for label `i`. A graph with zero edges has mask zero. Both stored tables include two complete proofs under `examples`.

The short check covers 9,056 queries. The extended check covers all 402,392 queries of the earlier full enumeration, with 227,988 infeasible, 146,631 nonempty upper tables and 30,655 lower witnesses using partitions. Both runs compare 2,247 matching limits across 759 mask pairs and test 68 proof corruptions. Every one of the 212 unpruned sweeps with no installed edges reaches the predicted trial count. The larger complete-mask checks measure a single matching limit. For more than twelve labels they skip the dense producer and certificate reader. These are deterministic checks of synthetic inputs.

## Edges that can vary independently

Sections 12–15 ask how many edges can be switched independently around a current graph `H`. Fix the mandatory and permitted edges `E` and `Z`. An answer consists of lower and upper masks `L` and `U` with `E ⊆ L ⊆ H ⊆ U ⊆ Z`. The switches are the edges in `U` outside `L`. The matching number and the set of possible local counts give different answers.

~~~sh
python3 -IB intervals.py > intervals-repeat.json
cmp intervals-repeat.json intervals.json
python3 -IBO intervals.py > intervals-optimized.json
cmp intervals-optimized.json intervals.json
python3 -IB intervals.py --full > intervals-extended.json
cmp intervals-extended.json intervals-full.json
~~~

For a three-edge star on four labels with all six pairs permitted, run the following in this directory.

~~~python
from stability import Stability, verify

star = Stability(4, 0, 7, 63)
lo, hi, proof = star.matching()
print((hi ^ lo).bit_count(), verify(4, lo, hi, proof))  # 2 1
print(star.counts(t=4, d=0, s=3))                     # (7, 7)
lo, hi, proof, score = star.weighted((1, 2, 4, 8, 16, 32))
print(score, verify(4, lo, hi, proof))                # 6 1
~~~

`stability.py` uses vertex subsets to obtain maximum matchings. `Graph(n, h).proof()` deletes a vertex when this reduces the matching size and uses connected components at the end. A shared proof is `[matching, separator, blocks]` with the same edge and label masks used above. The checker `verify` confirms disjoint matching edges in the lower graph, a partition bound on the upper graph and equality of the two values. This certifies constancy throughout the interval. Optimal width is checked separately.

- `matching()` minimizes the number of optional matching edges at the lower endpoint. It calls the single-limit sweep with `H` compulsory to obtain the upper endpoint.
- `weighted(weights)` accepts one nonnegative integer per label pair in lexicographic order, supplied as a tuple. It uses separate recurrences for the cheapest completion and the heaviest permitted extension. The last result is the total free weight.
- `counts(t, d, s)` maximizes the number of switches preserving every contributed count for those local parameters. It uses the earlier profile routine for empty contributions. For a nonempty contribution that reaches `s` it scans matching supports, accounts for any incident-label deficit and fills to the size quota. A global installation still needs exactly `s` sites.

The short test covers all 1,100 labelled graphs on zero through five labels. The full test extends this to 33,868 graphs through six labels. `intervals.py` computes matching size independently by edge deletion and tests every separator by merging the endpoints of the remaining edges. In the full test all three values agree. There are 31,010 cases in which the deletion procedure uses more separator vertices than the minimum needed among optimal partitions. Both runs reject 18 invalid proof checks.

On two through four labels the full interval test enumerates all 4,164 triples of masks. It tries every interval around each graph and every `t` from two through `n`, `d` from zero through two, and `s` from zero through the allowed edge count plus `d + 1`. It obtains the reference sets by choosing paired sites and single hits directly. For each selected optimum it checks every intermediate graph as well. The 278,541 queries include 115,857 empty contributions, 73,374 nonempty ones ending before `s` and 89,310 reaching `s`. In the short test, four labels use only `E = 0`, `t = 3`, `d = 1` and `s = |H| + 1`.

The weighted test uses ascending powers of two, the repeating sequence 0, 1, 2 and descending powers of two. These are three runs per triple, including coincident choices on two labels. The short four-label test uses the complete permitted mask for these runs. In 473 of 12,492 extended runs the selected optimum had fewer switches than the unweighted maximum. Ties can occur. This count concerns the returned optimum. It does not exclude a different optimizer with the same weight. The code is intended for small exact examples and uses exponential tables.

## Certificates for preserving all counts

The following commands run the checks for Sections 16–21. The short runs form part of the collection checks. The extended runs include all masks on four labels and further cases through ten labels, with a separate structured exercise through 96 labels.

~~~sh
python3 -IB switches.py > switches-repeat.json
cmp switches-repeat.json switches.json
python3 -IBO switches.py > switches-optimized.json
cmp switches-optimized.json switches.json
python3 -IB switches.py --full > switches-extended.json
cmp switches-extended.json switches-full.json
python3 -IB ranges.py > ranges-repeat.json
cmp ranges-repeat.json ranges.json
python3 -IBO ranges.py > ranges-optimized.json
cmp ranges-optimized.json ranges.json
python3 -IB ranges.py --full > ranges-extended.json
cmp ranges-extended.json ranges-full.json
~~~

### Single settings

In this four-label example the mandatory edge is (1,3). The current and permitted graph is a four-cycle. Keeping every source count allows two independent switches. Maximizing the total switch weight permits a different choice.

~~~python
from windows import Window
from switchproof import check

window = Window(4, 16, 30, 30)
proof = window.issue(t=2, d=2, s=2)
print(proof[:2], check(4, 16, 30, 30, 2, 2, 2, proof))  # [18, 30] 2
print(window.weighted(2, 2, 2, (10, 10, 1, 1, 1, 10)))  # (28, 30, 10)
~~~

- `windows.py` produces the two endpoints and a width certificate. For the nonempty contribution reaching the cap it prices perfect matchings of an augmented graph. Its alternative `overlap` routine first maximizes installed overlap and then the number of incident labels. Those two priorities are encoded in one integer cost. Only the first price assignment is needed in the certificate.
- `blossom.py` implements a primal–dual matching search with nested odd cycles. Its edges are triples `(i, j, cost)` for `0 <= i < j < n` and nonnegative integer costs. `dual.py` checks a perfect matching against doubled integer prices, or checks disjoint odd sets separated from the rest. Neither file needs a matching package.
- `switchproof.py` checks a proposed interval. It imports only the two proof readers and standard library modules. It recomputes the incidence, price and size tests and any necessary exclusion of larger graphs. For the latter it reuses `Reader.exclude`, the local threshold check in `reader.py`.
- `Window.weighted` uses nonnegative integer weights on all unordered label pairs. It returns a lower graph, upper graph and total free weight. Its prefix and subset calculations have separate enumeration checks. The width certificate covers the unit-weight objective only.

A certificate is the JSON list `[L, U, original, payment, upper, records]`. The edge masks are followed by a matching-size witness for `H`, a perfect-matching price certificate when needed, a matching-size witness for `U` when different from `H`, and a threshold table when required. An unused witness is `null` and an unused table is `[]`. A matching-size witness consists of disjoint vertex pairs, a separator mask and a list of disjoint odd vertex masks. A perfect-matching price certificate consists of vertex pairs, signed vertex potentials and entries `[odd_mask, positive_price]`. Original vertices precede auxiliary ones. All vertex labels start at zero. Use the supplied instance when checking a proof.

The short run checks 2,257 contributions, 2,136 weighted instances and 192 separate matching graphs. The extended run checks the following families.

| Family | Contributions | Weighted | Construction |
|---|---:|---:|---|
| Two through four labels | 278,541 | 278,541 | All the earlier `intervals.py` queries, including a comparison with the support recurrence |
| Five labels | 12,288 | 1,024 | Every current graph with no installed edges, all pairs permitted, every quorum, drop budgets zero through two and cap at the minimum possible count. Weighted tests use quorum five and drop budget zero |
| Five through ten labels | 2,048 | 2,048 | Four settings for each of 512 seeded masks with five through nine permitted edges |

Direct checks choose paired sites and single hits and compare all lower and upper candidates to the current count set. For each of the 98,232 cases reaching the cap the two matching prices gave the same required size before adding any final sites. The selected width optimum had lower weight than the best weighted choice in 13,629 queries. The selected weight optimum freed fewer edges than the largest width in 3,839. These counts describe the returned choices, including ties.

Separately, the matching test compares with a vertex subset recurrence on all 32,768 graphs on six labels with one deterministic price pattern per graph and 1,024 seeded cases of size zero through sixteen. The extended run includes 8,573 certified failures. It exercised 3,508 contractions containing earlier cycles and 548 expansions. The two-triangle example has a positive odd-set price. Removing its only joining edge makes a perfect matching impossible. The 24 negative tests include damaged proofs and invalid inputs.

The larger stars and cycles use no installed edges and a quorum equal to the label count. Cycles use the complete permitted mask. Stars do so through 24 labels. The stars on 48 and 96 labels allow exactly their existing edges. These checks do not run the exponential weighted recurrence. The new price reduction concerns only the lower endpoint. General upper-endpoint search, certificate size and checking can still be exponential.

### One interval over several settings

Keep the required hits `B` fixed. For each integer drop budget `D` in `[p, q]` the quorum is `B-D`. The same switch choices must preserve the original count set at every total in `[low, high]`. The original count sets may differ between settings.

~~~python
from box import issue
from switchproof import check_range

query = (3, 0, 1, 7, 3, 0, 1, 0, 2)  # n, E, H, Z, B, p, q, low, high
proof = issue(*query)
print(proof[:2], check_range(*query, proof))  # [1, 1] 0
~~~

`box.py` chooses a permitted mask and one drop budget at the largest total. A range proof stores these two integers followed by the ordinary interval proof. In the example the separate budgets allow widths one and two. A common interval permits zero free edges. For a weighted calculation use `reduce_query` and call `weighted` on its returned window with quorum `B-D`, its returned budget `D` and the largest total.

`ranges.py` checks both objectives directly at every setting. The short run covers 885 rectangles. The extended run takes all triples on two through four labels and the five-label family above. For each it sets `B` to `n` and `n+1`, budgets from `B-n` through `B-2` and totals from zero up to each distinct choice among `floor(B/2)`, `ceil(B/2)`, `B` and `|Z|+B-1`. The 36,253 rectangles contain 707,454 settings, including repeated settings across ranges. The reduction removed permitted edges in 6,367 cases. In 414 cases every separate budget gave a strictly larger width than the common width. Six malformed or incompatible proofs and inputs were rejected.

All checks here concern finite synthetic local models. A graph satisfying the local rule can still be inadmissible under a joint installation constraint.

## Signed values and exact lower prices

Sections 22–26 allow a signed integer value for each edge that can vary. Negative switches can always be fixed at their original status. Among unused permitted edges of value zero, the new producer also keeps them fixed. The existing nonnegative routines above retain their original conventions.

~~~sh
python3 -IB weighted.py > repeated-weighted.json
cmp repeated-weighted.json weighted.json
python3 -IBO weighted.py > optimized-weighted.json
cmp optimized-weighted.json weighted.json
python3 -IB weighted.py --full > extended-weighted.json
cmp extended-weighted.json weighted-full.json
~~~

For the five-label example in Section 24 run the following here. The returned mask 519 has edges 01, 02, 03 and 34. These cost nine in total, leaving seven units free.

~~~python
from core import issue, issue_range
from corecheck import check, check_range
from windows import Window

x = Window(5, 3, 543, 543)
v = (0, 0, 3, 3, 4, 0, 0, 0, 0, 6)
proof = issue(x, 5, 0, 4, v)
print(proof[0], len(proof[4]))                  # 519 4
print(check(5, 3, 543, 543, 5, 0, 4, v, proof))  # 7

y = Window(3, 0, 1, 7)
settings = (3, 0, 1, 0, 2, (2, 1, 3))
joint = issue_range(y, *settings)
print(joint[:2])                                # [1, 1]
print(check_range(3, 0, 1, 7, *settings, joint)) # 0
~~~

### Certificate format

`core.py` returns `[L, U, rank_H, seed, branches, rank_U, excess]`. A range prepends the restricted mask and selected budget, giving `[mask, budget, proof]`. The rank fields use the same matching and separator certificates as above. The seed lists single-edge bit masks for disjoint edges in the lower graph. It and the branch list are empty for the empty and rigid cases.

- Every branch is `[filler_mask, proof]`. Sort the current edges by residual price and then by increasing bit index. Pinned edges have residual price zero. Take the first `q` as in Theorem 13 and use combinations in lexicographic order of their positions. Delete the filler edges only while finding the disjoint core.
- Retain the remaining incident labels in increasing order, renumbered consecutively from zero. With `m` retained labels, the proof is null if `m < 2r+k`. Otherwise append `m−2r` auxiliary vertices, marking the first `k`. A marked auxiliary pays the cheapest remaining price incident to its partner. In particular the floor does not reduce the required matching size. A branch proof is either an odd-set obstruction or the perfect matching certificate of Section 18.
- Every excess record is `[graph_mask, rank_proof]`. It covers a minimal positive optional set above the upper optimum. The graph mask includes the current graph. The reader regenerates all such sets, checks that each changes the contribution and rejects omitted, duplicate or extra rows. There can be exponentially many.
- `corecheck.py` uses only `dual.py` and the standard library. It checks the supplied lower graph by the seed, incidence, size and equality of prices. It checks the upper contribution and all excess records. It returns the free value. Invalid data raise `ValueError`. `signed_perfect` and `checked_signed` separately exercise signed matching prices, using different additive shifts and the same nonnegative odd-cut condition.

### Reproduction scope

The [short table](weighted.json) includes 6,755 single queries and 5,592 rectangles. Both tables include the scalar-price example, a fixed negative switch, a narrowed mask and 23 rejected corruptions or invalid inputs. The short test limits four-label cases to current graphs identical to the permitted graph, at drop budget one and totals two and current size plus one, dropping duplicate totals.

The [extended table](weighted-full.json) covers all nested masks on two through four labels. For each triple the single settings use every quorum from two through the label count, drop budgets zero through two and totals zero through permitted size plus budget plus one. The two- and three-label cases use every assignment from −1, 0, 1. Four labels use one deterministic price pattern per permitted mask. The short test uses the same pattern for every label count. Rectangles use the Section 20 family above, with the corresponding repetitions across value assignments. Both tests add seeded cases on five through ten labels with six to nine permitted edges. The short test adds 32 such cases and the extended test adds 384.

For every query `Direct` from `switches.py` tries all sets of paired hits and all possible numbers of single hits. All lower and upper candidates are compared with the desired count sets. The extended run checks 335,291 single settings and 41,047 rectangles containing 601,280 settings. There are 232,242 single-query branch records. Of these 62,084 fail the incident-label test, 4,202 have no perfect matching and 165,956 have finite prices. Among finite branches 29,303 use positive odd-cut prices.

The larger stars and complete graphs use a single branch at each of 12, 24, 48 and 96 labels in the extended test. The separate signed matching panel compares with an independent subset recurrence on 2,048 graphs of order zero through fourteen, including prices of magnitude up to 2^70. The `middle` rows are triples of permitted disjoint edges, optimum width and minimal excess count for the sharp Section 25 family. Twelve disjoint edges require 924 records in this format. None of these counts measures physical performance.

## How long and how high can strict cost gaps be?

[Sections 27–31](../../preprints/masked-capacity/paper.pdf) · [Program](runs.py) · [Complete table](runs.json) · [Run limits](../../lean/IntervalCertificates/GroupGapRun.lean) · [Height bound](../../lean/IntervalCertificates/GroupGapPrice.lean)

Run `python3 -IB runs.py` from this directory and compare standard output with `runs.json`. The program uses the Python standard library. All dual prices and comparisons are exact. No optimization package is needed.

For a fixed graph, the program tries every subset of optional edges alongside the mandatory edges. It computes the maximum matching size by conditioning on whether a particular vertex is omitted or used with one of its available neighbours. It retains minimum costs at each admissible size. At each floor it tests price zero and all nonnegative intersections of distinct size lines. A record is `[primal minimum, price numerator, denominator, scaled dual]`. Divide the last entry by the denominator to obtain the dual value.

The second step checks all size inequalities and requires minimizing sizes covering the floor from both sides. At price zero a single minimizing size meeting the floor suffices. These witnesses prove the dual maximum even for a reader which omits the intersection search. The checks share the enumerated minimum-cost table. Nine corrupted records are rejected. Any positive difference between primal and dual counts as strict before rounding.

| Key | Construction and scope |
|---|---|
| `small` | All assignments of absent, fixed and optional edges through four labels. One deterministic signed price pattern per mask, with every feasible rank and incidence threshold satisfying the condition of Section 27. Includes zero thresholds for the abstract theorem. 7,572 queries, 38,560 floors. |
| `larger` | 448 seeded queries on five to eleven labels, at most twelve edges, with integer charges between −4 and 11. Neither this panel nor the small panel contains a strict floor. |
| `odd` | Sharp runs of lengths one to ten. For length `m`, there are `2m+3` labels and `2m+4` edges. The script also tests the two alternatives for each subset. |
| `even` | Cycles on `2p` labels for `p = 2,…,12`. Fix all but one edge of the first perfect matching. Its remaining charge is `p+1` and the other matching costs two per edge. In both families the arrays start at floor `p`. The gap arrays end at `2p−1`, the full records at `2p`. |
| `combined` | Two disjoint odd examples of lengths one and two, with the second component's prices multiplied by eight. The strict floors are 8, 11 and 12. Records start at zero. |
| `height` | Every triple `1 ≤ i < d < p ≤ 7`. Each row lists `p, d, i, subgraphs, primal, price numerator, denominator, gap`. The cycle is repriced for each chosen position. The bound is tested across its entire run. |
| `ratios` | Entries `p, d, i, gap/(pC)` use Fibonacci parameters and the proved cycle formula. These larger entries are arithmetic evaluations only. |

The small and larger checks allow signed lower costs directly to test the exchange theorem. For an original signed *switch* reward, first reduce the masks as in Section 22. The gap height compares the integer minimum with a real-valued one-price bound. A fractional dual value may still certify the integer minimum after rounding.

## Integer charges and simultaneous sharp positions

[Sections 32–38](../../preprints/masked-capacity/paper.pdf) · [Program](integer.py) · [Reference output](integer.json) · [Two positions](../../lean/IntervalCertificates/GroupIntPair.lean) · [Fixed-cap inequality](../../lean/IntervalCertificates/GroupIntScale.lean)

Run `python3 -IB integer.py` in this directory and compare standard output with `integer.json`. The standard-library program uses integer arithmetic and rational intervals. It does not call the preceding graph or envelope routines. All checks raise exceptions on failure, including under Python optimization.

| Key | Scope and interpretation |
|---|---|
| `unit` | Construct upward closed families recursively by nested slices at the last coordinate. Test all 167 nonempty families on four items, all price lists in `{-2,0,K}^4` for each of `K=1,3` and every floor from 0 to 4. The minimum is compared with the larger of the bounds at prices 0 and K on 67,635 floors per K. A separate two-item example checks failure without upward closure. |
| `cycles` | For every `3 ≤ p ≤ 8` and `2 ≤ d < p`, fix d edges of one alternating matching. Search each subgraph by bipartite augmentation. Of 42,672 subgraphs, 2,787 admit a perfect matching. For each `1 ≤ i < d` and `2 ≤ C ≤ 9`, calculate the proposed prices and enumerate actual feasible costs. Across 448 targets this scores 68,528 feasible subgraphs, counting repeats under different charges. All 448 attain the predicted gap, and 361 retain a positive gap after rounding. |
| `cycles.examples` | Each row gives `[p,d,i,C,primal,d × dual,d × gap,rounded gap]`. The primal is a minimum over sizes at least `p+i`. To verify dual optimality, the program takes the line through the least costs at sizes p and p+d. It checks positive slope and strict separation of every other size. Those two supporting options certify optimality throughout the interval. |
| `cycles.multisets` | For `3 ≤ d < p ≤ 7` and `2 ≤ C ≤ 5`, assign all pairs of nondecreasing price lists in `1,…,C` on the two optional alternating classes. This panel checks 69,935 pairs. Of them 5,540 have the prescribed adjacent minimizing sizes. The experiment makes no assumption that a price list attaining an individual maximum is uniform. |
| `cycles.pairs` | Of 140 choices `(p,d,C,i,k)` with `1 ≤ i < k < d` in that panel, 56 admit simultaneous maxima. The search compares observed pairs with the criterion in Section 35 and checks all intervening positions on the same instance. It also checks every constant cycle proposed by the criterion. Six triples `(p,d,C)` realize a whole sharp run. These figures count unrounded maxima. |
| `scale` | For caps 2 through 200, `winners` records the maximizing integer price in cap order. The program brackets each square root using integer square root at scale `10^18`, leaves its squared factor exact and requires strictly separated winning intervals. Rows of `bounds` give cap, winner and lower and upper rationals through cap six. A separate comparison for all 27,397 reduced fractions `0 < A/B < 1` with `B ≤ 300` isolates the radical and checks the signs before squaring. |

The construction panel and the multiset search share the graph enumeration. These finite checks verify examples and comparisons. The universal statements and the limiting argument have separate proofs in the paper.
