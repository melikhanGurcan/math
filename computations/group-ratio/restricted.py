"""Compare one-cutoff evaluation with full endpoint maximization."""
from math import comb
import json


def require(test, detail):
    if not test:
        raise ValueError(detail)


def active(n, t, k):
    if k == 0:
        return 0
    return max(n-1+comb(2*k-1, 2), k*(n-k)+comb(k, 2),
               comb(min(n, 2*k+1), 2) if t <= 2*k+1 else 0)


def cutoff(n, t, p):
    low, high = 0, t//2+1
    count = 0
    while low+1 < high:
        j = (low+high)//2
        count += 1
        if active(n, t, j) <= p:
            low = j
        else:
            high = j
    return low, count


def costs(n, t, a, h, p, q, j):
    c = (t+1)//2
    selected = max(c, t-h-1-j)
    direct = 1 + (a*q+h-selected+p-1)//p
    # Ascending full search without consulting the cutoff.
    options = []
    for y in range(c, t):
        width = max(0, t-y-h-1)
        capacity = max(p, active(n, t, width))
        options.append(1-((y-h-a*q)//capacity))
    require(c <= selected < t and options[selected-c] == direct == max(options),
            ("endpoint", n, t, a, h, selected, direct, options))
    return selected, direct, options


def main():
    profiles = queries = comparisons = endpoints = interior = 0
    first = None
    sample = []
    for n in range(2, 129):
        peak = 0
        for t in range(2, n+1):
            p = max(t-1, comb(t-1, 2))
            q = active(n, t, t//2)
            j, count = cutoff(n, t, p)
            require(count <= (t//2).bit_length(), ("comparison count", n, t))
            profiles += 1
            comparisons += count
            previous = 0
            for k in range(1, t//2+1):
                now = active(n, t, k)
                require(previous < now and (now <= p) == (k <= j), ("cutoff", n, t, k))
                previous = now
            switch = max(1, t-1-j-(t+1)//2)
            for h in sorted({1, 2, 7, max(1, switch-1), switch, switch+1, t, 10**30}):
                for a in (1, 3, 20, 10**30):
                    y, total, vals = costs(n, t, a, h, p, q, j)
                    queries += 1
                    endpoints += len(vals)
                    if a != 1 or h != 1:
                        continue
                    if t >= 3:
                        peak = max(peak, total)
                    if t >= 5:
                        require(total <= (n+1)//2, ("dense", n, t))
                    if t == 4:
                        require(total == (4 if n == 5 else (2*n+1)//3), ("four", n))
                    if total > max(vals[0], vals[-1]):
                        interior += 1
                        if first is None:
                            first = dict(n=n, t=t, q=q, P=p, cutoff=j, y=y, factors=vals)
        if n >= 3:
            require(peak == (4 if n == 5 else (2*n+1)//3), ("maximum", n))
            if n <= 12 or n in (18, 64, 100, 128):
                sample.append([n, peak])
    require(first == dict(n=18, t=9, q=62, P=28, cutoff=1, y=6, factors=[3, 4, 3, 3]),
            ("interior observation", first))
    print(json.dumps(dict(n_min=2, n_max=128, threshold_pairs=profiles, queries=queries,
                          cutoff_comparisons=comparisons, endpoint_evaluations=endpoints,
                          unit_cases_both_ends_fail=interior, first_interior=first,
                          threshold_at_least_three=sample), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
