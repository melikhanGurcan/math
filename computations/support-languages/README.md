# Counting support families and prescribing active row counts

At length three the independent coefficient partition gives 245 products of cells, while there are only 177 distinct families of feasible supports. For a different statistic, the possible numbers of active extra rows can have arbitrarily many gaps. We compute the family count for every length and give an exact length threshold for realizing all subsets of a prescribed range.

## The model and its two alphabets

Use the [chain equations and ratio argument](../coefficient-stability/). For each block the input pair has weights $a,b$, the output pair has weights $c,d$ and the extra row $E_i$ has weight $e$. All are nonnegative, the output pair becomes the next input pair, and
$$
c+d=a+b+e,\qquad d-c=2b-\tau_i e.
$$
Normalize the entire nonzero weight vector to have sum one. Its labelled support consists of the strictly positive coordinates. For a fixed slope word, write $K$ for the set of attainable numbers of positive extra weights. These counts concern rows of this mathematical model. No relation between one positive row and one physical source is assumed.

Use **seven slope letters**, numbered from 0 to 6 in increasing order of the cells
$$
(-\infty,-1),\quad\{-1\},\quad(-1,0),\quad\{0\},\quad(0,1),\quad\{1\},\quad(1,\infty).
$$
Use all seven even at the last position. The terminal merger will be reflected in language equality.

The **support observations** are an initial pair label (absent, first alone, second alone, both), followed at each block by the bit $[e>0]$ and the output pair label. They record a labelled support bijectively. With $x=b/(a+b)$ the six states in order are absent, $0$, $(0,1/2)$, $1/2$, $(1/2,1)$ and $1$. The function `geometric` computes every possible next state. For a positive pair the new ratio is obtained from $x+1/2$ and $(1-\tau_i)/2$ by a strictly positive mixture when $e>0$, or from $x+1/2$ alone when $e=0$. For an absent pair use $(1-\tau_i)/2$ if $e>0$ and remain absent otherwise. Only ratios in $[0,1]$ are allowed. Each listed transition works from every representative of its incoming state, so any path can be lifted sequentially. The all-zero observation is common to every word. Retaining it in equality tests and discarding it in projections is exact.

## Comparing two languages

Encode a set of states by a six-bit mask. After a given observation prefix, maintain the subset of reachable ratio states. A transition takes the union over that subset restricted to the observed bit and output label. The singleton for $x=1$ may be replaced **after observation** by the singleton for $(1/2,1)$ because they have identical future transitions. This replacement concerns only a singleton. In particular it does not merge the two possible visible labels.

1. The four initial observations give masks 1, 2, 16 and 28. The closed set of masks is 0, 1, 2, 4, 8, 16 and 28. Mask 0 means impossible, while mask 1 means the pair is absent.
2. To compare two slope words, start with the four diagonal pairs of initial masks. Read the two letters at each position in parallel. For each pair of masks use the same one of the eight possible observations on both sides, retaining all resulting pairs except $(0,0)$. Once both sides are impossible, no later letter can restore either side.
3. By induction this set records exactly the pairs of reachable subsets for all shared observation prefixes that remain possible on at least one side. At the end accept precisely if no pair has exactly one zero component. A disagreement at an intermediate stage can disappear if the corresponding prefix has no feasible extension.

The equality automaton has 786 reachable states. Splitting classes by acceptance and then by the classes of all ordered successor states until stable yields 25 states. The program checks every edge and acceptance bit of the quotient.

## Counting one representative per family

For a first slope word, keep the state comparing its prefix with itself, together with all states comparing that prefix to a lexicographically smaller second prefix of equal length. On a new letter $a$, already smaller prefixes may take any second letter. The equal prefix may branch into a smaller one by taking $b<a$. The diagonal state follows $(a,a)$. Accept when none of the smaller comparisons accepts. Exactly the first word for each support family survives.

The 54 reachable states reduce to the following ten, numbered in breadth-first order from 0. Each digit is a destination, including repeated destinations. Read the columns from letter 0 through letter 6.

| State | Destinations | Accept |
|---|---|---|
| 0 | 1223344 | yes |
| 1 | 5223344 | yes |
| 2 | 6627384 | yes |
| 3 | 2227722 | no |
| 4 | 8223384 | yes |
| 5 | 9223344 | yes |
| 6 | 6666666 | no |
| 7 | 6627722 | no |
| 8 | 2227384 | yes |
| 9 | 9223346 | yes |

Let $M$ count letters on each transition, $v_0$ be the acceptance column and $v_{n+1}=Mv_n$. Then $F_n=v_n(0)$ counts distinct families. The [Lean proof](../../lean/IntervalCertificates/LanguageCounts.lean) checks the initial counts and recurrence for the displayed automaton. The [formal reduction](../../lean/IntervalCertificates/MachineRefinement.lean) and the exhaustive finite computation provide two checks of this table.

The initial values are $1,5,31,177,1014,5835,33586,193411$. Direct multiplication gives $v_8+14v_5=6v_7+v_6+8v_3$. Applying $M^n$ and taking the initial component proves
$$
F_{n+8}=6F_{n+7}+F_{n+6}-14F_{n+5}+8F_{n+3}.
$$
Summing yields
$$
\sum_{n\ge0}F_n z^n=\frac{1-z-9z^4+8z^7}{(1-z^2)(1-6z+8z^3)}.
$$
The count includes the empty support family when it occurs. It is also the count of distinct families of inclusion-minimal supports, since all feasible supports are precisely the nonempty unions of minimal ones.

## Prescribing arbitrary subsets

For every $k\ge1$, let $m=2k+(k\bmod 2)$. Every subset $S$ of $\{1,\ldots,k\}$ is attainable as $K$ at this common length. The same construction realizes $S$ when restricting to inclusion-minimal supports.

A numeral in a word below is a slope letter, so `20` is a two-block word. The terminal pair after `20` is absent or has ratio one. In the positive case the ratio before `20` must be zero and the two extra weights must both vanish. Indeed letter 2 sends a positive path to a ratio at least $1/2$, with equality only from zero ratio and zero extra weight. A new start there gives a ratio strictly above $1/2$. Letter 0 then requires the incoming ratio to be at most $1/2$, with only the free transition to one from equality.

For the empty set use $m$ letters 0. No start is possible and a positive ratio increases by at least $1/2$ at each step, so three letters suffice to exclude all nonzero paths. For nonempty $S$ let $j=\max S$.

* Begin with `20`, then encode positions $j,j-1,\ldots,1$ in descending order. A selected position is encoded by letter 2.
* In each run of unselected positions, encode each consecutive pair by `6620`. For one leftover unselected position use `620`, shortened to `6` if it is the last position of the word.
* Pad on the left with letters 0 to reach $m$. The first position is selected. The first positions of the tokens `6620` and `620` form a nonadjacent subset of positions 2 through $j-1$. Their combined overhead is at most $2\lfloor(j-1)/2\rfloor$. Hence the unpadded length is at most $2+j+2\lfloor(j-1)/2\rfloor\le m$.

After the prefix the pair is absent or has ratio one, with zero extra cost. On a positive path of ratio greater than $1/2$, letter 2 requires a positive extra weight and can give ratio one. It always leaves the ratio greater than $1/2$. From absence it can start with both output coordinates positive. The tokens `620` and `6620` cannot start a path. A positive input of ratio above $1/2$ must pay at the first 6. The last 6 before `20` must pay to attain ratio zero, always possible since its slope exceeds one. Thus the tokens cost exactly one and two, respectively, and return ratio one. A final single 6 also costs one on an active path. Each possible start therefore contributes exactly its position number as the total cost.

To retain a selected count on a minimal support, start there from absence and choose ratio one after every later selected position. A sub-support cannot start earlier because the corresponding inputs and extra weights vanish. It cannot start later because a new start needs both output coordinates, whereas the chosen later outputs have only the second. Every feasible sub-support therefore has the same count. Take a minimal one.

## Proving the length is optimal

For a length $m$ with a nonempty family, minimize the number of positive extra rows. The maximum of this minimum over such slope words is
$$
W(m)=2\lfloor m/4\rfloor+[m\bmod4=3].
$$
The minimum is unchanged when restricted to minimal supports, since passing to a sub-support cannot increase the count. A singleton $S=\{k\}$ requires $W(m)\ge k$. The first such length is the one used above.

Here is a finite verification for every length. Read slope letters from right to left. For each incoming ratio state record the minimum cost of a suffix ending at a positive pair. The empty suffix gives $(\infty,0,0,0,0,0)$. Prepending a letter replaces entry $i$ by the minimum of $u+c_j$ over its transitions with extra bit $u$ to state $j$. Reject an all-infinite vector. Otherwise emit the minimum and subtract it from every entry. A common shift commutes with the recurrence, so the sum of the emitted costs gives the minimum over all initial states. If the absent state attains the minimum, enter an absorbing state emitting zero. The free absent path preserves this optimum under every further prefix and costs cannot become negative.

The function `sharp_bound` explores the closure in letter order, numbering the absorber 0 and the initial vector 1. It finds 15 other states including the initial vector. Let $V_n(i)$ be the largest additional cost from state $i$ in $n$ steps. Start with all zeros, then maximize edge cost plus the previous value at the destination. With $U=\{1,2,5,6,9,12\}$ the following checks suffice.

* The complement of $U$ is closed and $V_5=V_4$ there. These coordinates stay fixed.
* For each state in $U$ at least one maximizing successor for $V_5$ is in $U$. All $V_n$ are nondecreasing by monotonicity of the update and nonnegative costs. Thus for every update from $V_4$ onward the maximum on $U$ can be taken using only successors in $U$.
* On $U$, $V_8=V_4+2$. The restricted update commutes with addition of a constant. Therefore $V_{n+4}=V_n+2$ on $U$ for every $n\ge4$.

The initial coordinate for $n=0$ through 7 is $0,0,0,1,2,2,2,3$, proving the formula.

## Independent checks and reproduction

The full projection uses a six-entry vector of bitsets. A transition of cost one shifts the bits by one. Take unions for all transitions with the same destination. The final union omits the absent state. Enumerating reachable bitset vectors through length seven finds no noninterval nonempty set before length seven. The word `2066205` gives $\{1,3\}$.

The [integer cone routine](../coefficient-stability/check.py) independently intersects the nonnegative orthant with the balance equations. For all 2,800 slope words of lengths one through four at rational representatives, we compare first representatives and extended-row counts against explicit rays and their unions. The same routine checks minimal counts for all 126 encoded subsets at $1\le k\le6$. The [reference output](expected.json) gives the two automaton reductions, initial family counts, projection summary (length, number of state vectors, number of sets, number with a gap), reverse recurrence checks and regression totals.

Run [check.py](check.py) here with standard Python 3.11 or later.

~~~sh
python3 -IB check.py | diff -u expected.json -
python3 -IBO check.py | diff -u expected.json -
~~~

## Scope of the Lean proofs

[LanguageCounts](../../lean/IntervalCertificates/LanguageCounts.lean) proves the recurrence for the explicit ten-state transition table. [ProjectionBound](../../lean/IntervalCertificates/ProjectionBound.lean) proves the worst-cost formula and its inverse threshold for the sixteen-state table. [MachineRefinement](../../lean/IntervalCertificates/MachineRefinement.lean) and [RealThreshold](../../lean/IntervalCertificates/RealThreshold.lean) link these tables to real certificates. [MachineMinimal](../../lean/IntervalCertificates/MachineMinimal.lean) gives the two state lower bounds. [PrescribedProjection](../../lean/IntervalCertificates/PrescribedProjection.lean) proves the construction for real slopes at every admissible length and gives the exact common threshold. The [minimality argument](../../lean/IntervalCertificates/PrescribedPivot.lean) retains the first active extra row when taking a minimal sub-support.

Across positive lengths, the only further count sets containing zero are $\{0\}$, $\{0,1\}$ and $\{0,1,2\}$. [PrescribedRange](../../lean/IntervalCertificates/PrescribedRange.lean) proves this classification. The two projections can still differ on a fixed input. For the word `31`, all supports give counts 0, 1 and 2, while minimal supports give 0 and 1. [PrescribedContrast](../../lean/IntervalCertificates/PrescribedContrast.lean) proves the example and excludes shorter disagreements.
