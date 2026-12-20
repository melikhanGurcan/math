# When the first two pieces can be joined

[Paper](../../preprints/timing-blocks/paper.pdf) · [Exact minimum](../../lean/IntervalCertificates/PairedEndpointExact.lean) · [Switch point](../../lean/IntervalCertificates/PairedEndpointSwitch.lean) · [Construction and check](anchor.py)

Take the finite contact family with the additional row $(1,1,c,c)$ in place of $(1,1,0,0)$. At one contact $t=4/3$, increasing $c$ from $3/4$ to $3/4+10^{-6}$ changes the minimum number of affine pieces from two to three. The minimum with fractional centres stays at two. Does the general supporting-pair routine detect this transition? It returns three affine pieces on both inputs.

## A bound for the unmodified routine

Use target zero, bounds $[1,2]$, distinct contacts $1<t_1<\cdots<t_k<2$, and $c\le1$. Let $G$ be the piece count from [the affine routine](ratio-affine.py), including splits at strictly interior stationary points of either sign. Write $x=r-1$, $y_i=t_i-1$, $b_i=(1-y_i)^{-2}$ and $h_i=b_i y_i^2$. At $k>0$ put $A=h_1/(b_1-c)$ and $T=1-h_1$. At $k=0$ put $A=1$. Then

$$
G=2k+1+\mathbf 1\{c<0,\ 1-c+2cA<0\}.
$$

**Proof.** All ratios are one or two. In the supporting-pair calculation the only height at two is 1. The minimum height at one is the lower envelope of the lines

$$
-cx,\qquad h_i-b_i x \quad(1\le i\le k).
$$

The anchor wins strictly at zero. At $x=y_i$ the height of line $i$ is $-y_i/(1-y_i)$. Subtract this value from any other contact line $j$ there. The difference is $(y_j-y_i)^2/((1-y_j)^2(1-y_i))>0$. The anchor is higher as well. Thus each line occurs on a nonempty interval, in contact order. Indeed its winning set is an interval containing its indicated point, and ties occur only at boundaries. For $k>0$ the first switch is exactly $A$.

With winning height $H(x)$ the centre is $1-H(x)$ and the common residual is $H(x)+x(1-H(x))$. Each contact gives $b_i(x-y_i)^2$, hence exactly two pieces. The anchor gives $x(1-c+cx)$. With $c\ge0$ its derivative is nonnegative. With $c<0$ it starts positive and has a strict interior zero exactly under the condition in the formula. This proves the count. Repeating a row or scaling a row by a positive factor leaves the normalized lines unchanged.

**Distance to the optimum.** The paper gives the minimum $N=2k+\mathbf1\{c>T\}$ when $k>0$. For $c\le T$, we have $A\le y_1/2$ and the derivative on the anchor interval is nonnegative. The switch and derivative claims are formalized in `switchFacts`. Hence $G=N+1$ there. If $T<c\le1$, the stationary split contributes at most one excess piece. For $k=0$ the constant centre 1 works, and the formula still gives $N\le G\le N+1$.

## A one-step correction

Try each of the first two centre lines on the union of their two pieces. Accept only if all cleared Bernstein coefficients on that interval are nonnegative. Keep the suffix unchanged. For the empty contact set use the constant centre 1.

- If $c\le T$ and $k>0$, the first two pieces end at the first switch and first contact. Extending the first contact tangent back to zero in $x$ works by the prefix construction in the paper.
- If $c>T$ and the anchor splits, its residual is concave and nonnegative on its entire interval. Its middle Bernstein coefficient is at least the average of its endpoint coefficients. Every other residual exceeds the common residual by a nonnegative affine function on this interval. The two anchor pieces therefore merge.
- In the remaining case no legal merge is possible since the count is already minimal.

This gives the exact minimum for the stated family, without supplying the target *count* to the repair. The output-length and repair arguments above are written proofs about the implementation. Lean verifies the underlying minimum and the switch lemma. It does not verify the Python code or assert optimality on unrelated rows.

## Reproduction

Run here with Python 3.11 or later.

~~~sh
python3 -IB anchor.py
python3 -IB anchor.py --full
~~~

The [short table](anchor.json) uses subsets of up to four interior sixths. The [extended table](anchor-full.json) uses subsets of up to four interior tenths and additional sets of up to 32 contacts near either endpoint. Both include the empty set. Each test uses distinct values among zero, one, just above one, the threshold and its immediate test neighbours. The perturbation is at most $10^{-6}$ and is halved relative to the remaining gap to one when necessary. The empty set uses one as a reference point. A second pass revisits every thirteenth set after rescaling, reversal and duplication. It contributes no extra primary cases.

For each feasible case, the check expands the quadratic coefficients directly and also calls a reader fitting values at both ends and the midpoint. A rejected target must include a pair and a rational mixing weight giving strictly negative contrast. Two readers must reject each of seven damaged witnesses. The digest covers the ordered rational inputs and the three lengths before repair, with null for failure.

The extended table has 1,333 feasible cases and 270 failed bounds. The unmodified routine used one extra piece in 770 feasible cases. The post-processing recovered the minimum in all 1,333. An additional scan of negative anchor values was selected **after** inspection of the first grid. It includes 11 cases where the minimum is three but the original length is four. For example, $t=19/10$ and $c=-3$ give $A=81/103$ and a stationary point at $x=2/3$. The estimates count pieces on constructed inputs. They do not compare running times.

**Scope of the output bound.** This bound need not persist under changing count ratios. Section 29 and [the distinct-ratio example](distinct.py) give a counterexample. The minimum in the shifted family and the output of the unmodified routine are different questions.
