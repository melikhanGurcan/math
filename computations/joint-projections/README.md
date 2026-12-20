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
