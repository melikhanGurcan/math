# Alignment shifts and one contiguous interval

20 December 2026. This local plan was fixed after checking the list of
four-track meeting identifiers in the existing manual archive, before
requesting the new audio and before computing these outcomes. There is no
independent registration timestamp.

## Selection

Use the first two available meetings in each list, in the order shown.
The nine earlier series and the earlier incomplete triples are excluded.

* Edinburgh · ES2009a, ES2010a, ES2011a, ES2012a, ES2013a, ES2014a, ES2015a, ES2016a
* Idiap · IS1006a, IS1007a, IS1008a, IS1009a
* TNO · TS3009a, TS3010a, TS3011a, TS3012a

Require complete, equal-length, uncompressed mono 16 kHz 16-bit Array1
channels 01, 02 and 05 with more than four complete seconds, plus four
tracks with timed words. Attempt each file at most twice. Keep any shortfall
visible. If no triples can be acquired, use the previous six as a sensitivity
study only. Do not replace based on label frequencies or outcomes.

## Analysis

Follow the paired study for both quotas (ten primary and eight secondary).
Start at audio sample zero and discard only a trailing partial second and
the first and last two whole seconds to keep identical observations for
every time shift. Split every second into ten blocks. Compare channels
01 and 02 against 01 and 05, using signed integer dot products on indices
10 through 1589 inclusive of each 1600-sample block. Add lags from -10
through 10 to the second channel's index. Choose the smallest maximizing
lag, even for silence and ties. Pass if some subset of the required size
has lag range at most eight samples. Score Z is pass for 01 and 02 minus
pass for 01 and 05.

Count distinct active word tracks at block midpoints displaced by d times
100 ms, using [start,end) for timed non-punctuation words. Ignore and count
entries lacking a usable time interval. Call a second O if at least two
midpoints have multiple active tracks, S if none has multiple and five or
more have one, X otherwise. Use d = 0, ±1, ±2, ±5, ±10, ±20. As a negative
control, rotate the zero-shift labels forward in lookup by half the retained
length rounded down, wrapping once. These shifts change the labels only.
The rotation is a descriptive check, with no independence assumption.

Compute mean Z in O minus mean Z in S within meeting. Expect a positive
baseline. Average meetings within room, then the three rooms equally.
If a required group is empty, report an undefined contrast and propagate
it to aggregates. Report every meeting, shift, sign and the negative control.
Compare the smallest mean over a common shift up to 500 ms in absolute
value with the mean of meeting-specific minima in that range.

At each alignment, find the shortest single interval of retained, consecutive
seconds in which permuting O and S, preserving their counts and holding X
fixed, can make that meeting's contrast nonpositive. Count X in the interval
length. Use zero if the contrast is already nonpositive. Keep the earliest
start on ties. Check this statistic by independent enumeration on short
sequences. It describes a worst-case perturbation, without a probability
model. No inference about people, rescuers or detection accuracy follows.
