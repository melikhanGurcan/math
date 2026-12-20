# Comparing group minima at successive site totals

[Research draft](../../preprints/group-ratio/paper.pdf) · [Scope](../../preprints/group-ratio/) · [Program](check.py) · [Reference output](expected.json)

Run from this directory with Python 3.11 or later. Both commands print the reference JSON. The program uses the standard library and verifies the digest of the [companion calculation](../group-counts/check.py) before loading it. Keep the two directories together.

~~~sh
python3 -IB check.py
python3 -IBO check.py
~~~

## Computing the ratio

The program uses the graph enumeration, coverage profiles and dynamic programming tables from the companion calculation. It reads the least number of groups for the same count set at $M$ and $M+1$ directly from the tables, independently of the closed formula for the minimum. All comparisons use integers.

Write $n$ for the number of ordinary labels, $B$ for the required occupancy after allowing spurious windows, $D$ for the drop allowance and $t=B-D$. The grid covers $2\le t\le n\le7$, $0\le D\le64$ and $1\le M\le99$. Each pair $t,D$ can be realized by taking $N=\max(n,t+D)$ and $F=N-t-D$. The targets are all nonempty subsets of the central block feasible at $M$. Feasibility at $M+1$ is checked separately.

| Ordinary labels | Comparisons | Largest ratio |
|---:|---:|---:|
| 2 | 4,355 | 2 |
| 3 | 8,645 | 4 |
| 4 | 21,385 | 4 |
| 5 | 33,930 | 5 |
| 6 | 62,849 | 6 |
| 7 | 91,309 | 7 |

All 222,473 comparisons include the equality criterion in Theorem 1. The subset with $t\ge3$ gives 196,343 additional checks of the stronger bound. In the output, the maximum ratio is an ordered pair of the new and old group minima.

## Checking the schedules

For each $n$ from 2 through 64 the program constructs two schedules, one before the increase and one after. It checks distinct positions, pulse counts, direct and reflected arrivals at both receivers, drop budgets and window occupancy. It uses a zero relative clock offset. All retained arrivals coincide with nominal centres. The 126 schedules are synthetic.

The triangle records store nominal times at the first receiver, site positions and the wall parameter. Each assignment gives a zero-based site index followed by the direct and reflected labels. A null reflected label means that both receivers drop the echo.

## Additional checks

Run each script with Python 3.11 or later and compare its output with the JSON file of the same stem.

- [restricted.py](restricted.py) checks the cutoff against all endpoints for 219,376 parameter choices through 128 labels. In 63 of the one-site tests, trying only the two extreme endpoints misses the maximum.
- [horizons.py](horizons.py) uses the graph profiles from the companion calculation through seven ordinary labels. It compares increments 1, 2, 3, 4, 8 and 13 up to a final size of 56. It checks 383,347 feasible transitions and 1,314 maxima whose extremal constructions fit the enumerated range.
- [allowance.py](allowance.py) tests the inverse guarantee on 31,821 budgets through 52 ordinary labels by maximizing over every endpoint at the claimed cutoff when positive and one site beyond it. The zero result means that no positive increase is guaranteed across the class.
