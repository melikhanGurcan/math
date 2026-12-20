# How small a change in timing reduces the minimum?

[Paper, Sections 8–9](../../preprints/timing-blocks/paper.pdf) · [Plan](bounded-plan.md) · [Profiles](bounded.json) · [Formal results](../../lean/IntervalCertificates/PairedLimit.lean) · [Data and attribution](README.md)

The absolute difference between two annotation offsets is at most a
real budget in the range 0 through 1000 ms. Each individual offset must
still lie between −500 and 500 ms. The prefix and suffix use one offset
each. X remains in place as excluded time where the lookup yields X.
There are no exchanges. We keep ES2011a separate from the earlier six
meetings. The unrestricted results were known before choosing this test.

## Reproduction

Use Python 3.11+ here. Only the last command requires NumPy. All commands
use the frozen input tables, without access to speech or transcripts.

~~~sh
python3 -IB bounded.py > repeated.json
cmp bounded.json repeated.json
python3 -IB bounded.py --full
python3 -IB bounded-direct.py
~~~

The default synthetic check covers all 81 ordered triples of one-position
labels with a common score. Each case is repeated with an eight-position
tail that forces strict score bounds. The third command extends that
comparison to all 6,561 pairs of instances built from two positions.
The short reference calculation constructs each split and all candidates
at each budget class directly. The final command checks every reported
winner and the value and tie inequalities for all 172,727,840 triples
from the fourteen recorded series. It uses independent prefix sums and
signed integer products, with a checked bound on the largest product.

## Reading the profiles

At each meeting and lag quota, each item in `steps` has the form
`[g, contrast, split, first, second]`.

* The row tagged −1 applies at zero. Rows with nonnegative tags are
  effective **strictly above** the displayed threshold in milliseconds.
  Use the last row with tag less than the budget. No interpolation is
  needed. A row at zero thus reports the right limit as the budget
  approaches zero from above.
* The signed rational is mean paired score in O minus mean paired score
  in S. `split` gives the prefix length in retained seconds. The last two
  entries are zero-based cell indices in ascending order of the boundaries
  of [the offset cells](cells.json). At equal contrast the least infimum
  of the distance wins, then the earliest split and the smallest ordered
  cell indices. Equal and adjacent cells both have infimum zero. Only
  equal cells are usable at budget zero.
* Every cell includes its left endpoint and excludes its right endpoint,
  except the final singleton +500. For distinct cells with the earlier
  cell ending at b and the later one starting at c, use the later offset c
  and the earlier offset max(a, c−B), where a is the earlier left endpoint
  and B is any budget above c−b. Assign them to prefix and suffix in the
  indicated order. For equal cells take either occurrence of the same
  left endpoint for both offsets.
* `undefined_from` uses the same strict threshold convention, with null
  meaning that every trial has both classes. If an undefined case occurs,
  the minimization still uses the defined cases. The first and second
  pairs in `lower_bounds` give lower bounds on score sum and count minus
  score sum in O and S, respectively. Strictly positive bounds allow
  the bit mask test (`fast`). `differing` counts changes of assigned
  label as the split advances, summed over ordered pairs of cells.
  `evaluated` counts contrast evaluations including initial splits.
  `full` counts all splits and ordered pairs.

Across 14 profiles there are 256 strict reductions. One additional
change, at a positive budget arbitrarily close to zero for IS1004a
with ten lags, affects only the witness. For that series the first
strict reduction requires more than 80 ms. In the other thirteen series
it occurs for every positive budget. None of the fourteen minima changes
sign. To recover the unrestricted optimum in ES2011a at quota ten the
budget must exceed 840 ms. Using 840 exactly still excludes that optimum.

## Why the mask works

For each score, rank the labels according to the effect of assigning
that score. Both unaffected class means lie strictly between zero and one
at every position with variable labels, by the sufficient test in Section 8.
At such positions a score of one raises either mean and a score of zero
or minus one lowers it. For fixed prefix and suffix cells this determines
two disjoint sets of steps, those decreasing and those increasing the
contrast. A strict drop cannot be the first occurrence of the minimum
if another drop follows before the next rise. A single signed subtraction
detects those cases across runs of equal labels. The earliest minimum
can therefore be found by checking the beginning and the retained drops.
The program scans the low bytes in the mask and compares the resulting
fractions by cross multiplication. With the strict test true in all
fourteen series, 5,086,143 evaluations were needed. These counts exclude
the cost of constructing masks, reading bytes, and checking the answers.
The worst case can still have a number of candidates proportional to
the length times the square of the number of cells.

The Lean file proves the real gap criterion and the mean ordering for
unaffected totals satisfying the bounds. It proves the signed digit
identity and the necessity of the selected bit under the stated walk
conditions. The Python implementation, scoring and AMI records were
checked separately.

## Third acquisition pass

The [local plan](bounded-plan.md) was recorded before the third pass.
There was no external timestamp. The AMI manual archive matched the
previously pinned 1.6.2 digest. We requested Array1 channels 01, 02 and
05 twice each for the same fifteen meetings listed in [the second
pass](robustness.md). Only the second request for ES2010a Array1-02
returned a waveform. The other 89 requests returned HTTP 503. No channel
was combined across passes. Thus no additional meeting or new balanced
estimate was available. The earlier panels and all scores were unchanged.
This is a sensitivity analysis of dependent labels derived from the
AMI Meeting Corpus, credited to the AMI Consortium under CC BY 4.0.
It provides no estimate of physical source counts or rescue accuracy.
