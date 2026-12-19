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
