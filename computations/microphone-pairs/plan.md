# Paired microphone comparison · analysis plan

20 December 2026. Local plan fixed before downloading the test audio or
computing new outcomes. This file has no independent registration time.
The earlier ES2002a, ES2005a and IS1000a observations motivated this test.
They are excluded, including all three associated series.

## Eligibility

Use the first two available four-track scenario meetings in each list,
in order, requiring matching readable 16 kHz mono 16 bit Array1 files
01, 02 and 05 and timed words in the pinned annotation archive.
If fewer than two are available, retain the available ones and report the loss.
Do not replace a meeting on the basis of group sizes or outcomes.

* Edinburgh · ES2003a, ES2004a, ES2006a, ES2007a, ES2008a, ES2009a
* Idiap · IS1001a, IS1003a, IS1004a, IS1005a, IS1006a, IS1007a
* TNO · TS3003a, TS3004a, TS3005a, TS3006a, TS3007a, TS3008a

## Paired outcome

Keep complete seconds from sample zero including quiet subframes. Split each
second into ten consecutive blocks of 1600 samples. Count distinct tracks with
active non-punctuation word intervals [start,end) at each midpoint. Group O has
at least two midpoints with two or more tracks. Group S has no such midpoint
and at least five with one track. Retain all remaining seconds as group X,
including silence. X is reported separately and excluded from the contrast.

Estimate lags on ordered pairs (01,02) and (01,05). Maximize the signed
integer dot product of samples 10 through 1589 in channel 01 with the
corresponding samples shifted by d in the second channel, over d from
-10 to 10 inclusive. Positive d means later in the second channel.
Take the smallest maximizing d, including ties on silence. A pair passes
when the range of its ten lags is at most eight samples. Also test any
eight of ten as a separate sensitivity check, without retuning.

Within each second set Z to the pass indicator for (01,02) minus the pass
indicator for (01,05). In each meeting report mean Z in O minus mean Z in S.
Expect a positive contrast. If either group is empty the contrast is undefined.
Report all four paired outcomes by group, per-meeting contrasts, equal-meeting
means by room and the equal-room mean. No pooled-seconds significance test.
Quantify sensitivity by finding the fewest O/S label exchanges within each
meeting needed to make a positive contrast nonpositive, when possible.
Report zero for a nonpositive contrast. This is an adversarial label perturbation
at fixed group sizes. No speaker count, detector accuracy or rescue inference.
