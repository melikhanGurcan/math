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
