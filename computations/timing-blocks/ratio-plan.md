# Ratio-dependent centres on short profiles

20 December 2026. Local design record. No independent timestamp.
This calculation explores a method prompted by earlier examples.
It uses only synthetic labels and scores.

## Retrospective cases

Use the same [two changes](slice.md) with every triple of row indices
allowed and no exchanges. Reconstruct the earlier 640 profiles with
Python's `Random(2026122004)`. For each zero-based trial draw length
2–9 and row count 2–4 independently with inclusive `randint`.
Draw each label string by a call to `choices("OSX", weights=(3,3,1), k=N)`.
On odd trials replace the first two letters in every row by OS.
Finally draw each score by `choice((-1,0,1))`.

Earlier exploration found a possible empty class in 239 profiles.
The [two-interval search](slice-refine.py) certified 374 minima and
left 27 defined cases unresolved. Given the true minima in those 27,
a preliminary enumeration found a violating convex combination in two
and finite certificates for the other 25. These results are known.
Regenerate selection by failure of the earlier routine and positivity
of the two minimum counts. Save full certificates for the 27.
Include the OSOS and OSSO example with scores (1,−1,0,0) separately.

## Additional profiles

Run 1,024 further trials with a fresh generator `Random(2026122101)`.
Keep the same order of draws and odd-trial prefix. Use lengths 3–13,
row counts 2–5, and scores by `choice((-2,-1,0,1,2))`.
Report possible empty classes, successes of the earlier search and
successes of the new search among all defined cases. Separate results
with a single certificate from those requiring a split. Record strict
mixture obstructions at the final target separately from any tentative
obstruction during search. Record every failure or disagreement.
Save a summary and reproducible checks on the certificates.

## Requirements

The new search receives only rows and scores. Its inputs must exclude
any precomputed contrast, list of attainable count pairs or enumeration
of paths. Select witnesses by minimizing linear forms, use exact
rational arithmetic, and allow splitting on an individual position
when a pair defeats a trial target. Recover minima including negative
ones. For a separate check enumerate paths, compare minima and test
the supplied functions on the whole ratio interval. Check rejection
of bad witnesses, broken intervals and false lower bounds.
Do not interpret synthetic frequencies as estimates for meetings.
