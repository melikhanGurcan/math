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
