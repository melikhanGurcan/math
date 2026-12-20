# A shared implementation for the two rules and their union

Freeze this design and [the generator](long-cases.py) before collecting times. Use 256, 512 and 1024 rows, five replicates, in each of six families. Retain every input. These are synthetic observations. The size parameter counts windows. Generate them once outside the timer.

1. At each violation, process the active pair.
2. Process the whole middle slope of the first offending triple instead. Find its threshold by repeated maximization of normalized residuals in each orientation.
3. Process both at the same radius, then take the larger update. Any permanent obstruction ends the search.
4. Use the [existing dual simplex proposal and exact read](lp-time.py).

Use the same prefix pass, slope order, scaled arithmetic and ordered clock scan for methods 1 to 3. Do not reuse an answer or cached input state from another method. Include sorting, checking the input, constructing and checking the certificate, and any numerical recovery in each measurement. Use one warm run per input followed by four cyclically ordered repetitions so every method is first once. Rotate by input number. Use process time in nanoseconds. Compare within-input medians, report ties separately and omit no missing certificate from the record. Timing comparisons require two accepted certificates. A disagreement in the optimum between accepted answers stops the study. Store the certificates and step counts. An accepted certificate proves the optimum for that input, independent of its timing.

Primary question: how often does the union take less time than either individual rule, and how often does it use fewer strict triple updates? Report the two comparisons separately and jointly. Also compare against the fourth method and record family and size. No inferential tests, claims of sampling from deployments, or cross-machine extrapolation. Check two deliberate separation families and small exhaustive or random instances separately without timing them.
