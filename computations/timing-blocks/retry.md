# A second acquisition pass and two separate sensitivity checks

20 December 2026. This plan was written locally before retrying the
unavailable channels and before running the new checks. There is no
external registration or timestamp. Outcomes in the previous report were
already known. The previous plan, data and estimates stay fixed.

## Acquisition

Follow the lists in [the initial plan](plan.md) in their printed order.
Skip ES2011a, whose complete triple is already in the original report.
Try the other fifteen meetings again using the same mirror, channels
01, 02 and 05 of Array1, and at most two requests per channel. Require
all three channels to be available during this pass, with the previous
PCM, duration and annotation checks. Record omissions. Keep any available
new meetings separate, including any beyond the second in a room, and
never substitute a previous meeting. Use the first two new meetings per
room for a new room-balanced average only if every room has two. Report
all newly available meetings. An unavailable file is not a zero effect.

Repeat the planned paired scoring, 11 lookup offsets, half-rotation and
shortest count-preserving local reassignment for both quotas. Also use
the closed continuous interval from −500 to +500 ms as defined by the
original label cells. Report individual minima and the shortest span
over those cells. The overlapping marks are a proxy, not ground truth
for the number of people.

## Exploratory calculations

Run these on the seven previously published records, whether or not any
new audio is acquired. Report ES2011a separately from the earlier six.
For both quotas and each retained meeting use the existing continuous
offset cells, frozen labels and paired scores.

1. At one alignment and within one interval, bound the number of
   exchanged O,S pairs. First minimize the number of exchanges to reach
   nonpositive contrast, then the interval length, then start. Also
   minimize span first, then exchanges, then start. Report these at
   nominal offset and over all allowed constant offsets, breaking any
   remaining ties by the smallest numerical cell representative.
2. Permit one change of alignment at a retained second boundary. Compare
   the minimum contrast over all splits and both offsets with the minimum
   for just one constant offset. Treat all seconds before the split as
   assigned the first offset and all others the second. This is a
   piecewise annotation lookup, not a change to the recording. Keep
   all X positions as obtained by that lookup and perform no exchanges.
   Report the earliest minimizing split, then smallest first and second
   representatives. Allow either part to be empty. Offsets may be equal.
   If any allowed alignment lacks either eligible class, flag undefined
   values separately and optimize only over defined alignments.
3. Check short synthetic cases by full enumeration and verify the recorded
   witnesses. These calculations are sensitivity tests conditional on
   the earlier records, without independence or probability assumptions.
