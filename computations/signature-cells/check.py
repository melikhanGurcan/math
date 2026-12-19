"""Reproduce the uniform-grid signature table in Section 6 of the arrival note."""
import json
from pathlib import Path
import runpy


catalogue = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                               'acoustic-catalogues' / 'check.py'))
Case = catalogue['Case']


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def scaled(pair, n):
    return range(n * pair[0], n * pair[1] + 1)


def arrival_signatures(case, n):
    """Use the direct arrival at receiver zero, with all times multiplied by n."""
    def index(centres, offset):
        return {n * t + error: 1 << (offset + i)
                for i, t in enumerate(centres)
                for error in range(-n * case.radius, n * case.radius + 1)}
    first = index(case.a, 0)
    second = index(case.b, len(case.a))
    for c in scaled(case.clock, n):
        # At a grid point every component interval has grid endpoints.
        # Each paired event has the same receiver-to-receiver shift.
        hits = {y: label | second[y - n + c] for y, label in first.items()
                if y - n + c in second}
        for w in scaled(case.wall, n):
            masks = []
            for x in case.sites:
                delay = w - 2 * n * x
                masks.append(frozenset(mask | hits[y + delay]
                                       for y, mask in hits.items() if y + delay in hits))
            yield (w, c), tuple(masks)


def compare_half_step(case, n, data):
    """Rescale by n/2 and compare the event-pair construction point by point."""
    factor = n // 2
    def times(values):
        return tuple(factor * t for t in values)
    # The other checker keeps receiver separation one even after rescaling.
    aligned = Case(times(case.a), tuple(factor * (t + 1) - 1 for t in case.b),
                   times(case.sites), times(case.wall), times(case.clock),
                   factor * case.radius)
    aligned.validate()
    alternative = {(w, c): tuple(map(frozenset, masks))
                   for w, c, masks in catalogue['gridded'](aligned)}
    require(alternative == data, 'event pairs compared with direct times')


def covered(groups, full):
    """Track all covered subsets, allowing omission or one mask per site."""
    seen = {0}
    for row in groups:
        seen = seen | {prev | addition for addition in row for prev in seen}
    return full in seen


def main():
    case = Case((30, 33, 36, 39), (29, 32, 35, 38), (2, 3, 4, 5, 6), (15, 20))
    case.validate()
    full = (1 << (len(case.a) + len(case.b))) - 1
    table = {}
    grid = {}
    signatures = {}
    feasible = {}
    for n in (1, 2, 3, 4, 6, 8):
        points = dict(arrival_signatures(case, n))
        if n % 2 == 0:
            compare_half_step(case, n, points)
        grid[n] = points
        signatures[n] = set(points.values())
        feasible[n] = {g for g in signatures[n] if covered(g, full)}
        table[n] = dict(points=len(points), signatures=len(signatures[n]),
                        admitting_cover=len(feasible[n]))
    require(all(s <= signatures[4] for s in signatures.values()), 'quarter-grid coverage')
    require(signatures[6] == signatures[8] == signatures[4], 'other even denominators')
    require(feasible[2] < feasible[4], 'lost covering signature')
    require(signatures[2] - feasible[2] < signatures[4] - feasible[4],
            'lost noncovering signature')

    # Labels 0 and 3 at each receiver give the same mask at site 5.
    mask = (1 << 0) | (1 << 3) | (1 << 4) | (1 << 7)
    witness = grid[4][75, -6]
    require(witness == tuple(frozenset([mask]) if x == 5 else frozenset()
                             for x in case.sites), 'specific quarter-grid signature')
    hits = [g for g in grid[2].values() if mask in g[case.sites.index(5)]]
    require(hits and all(g[case.sites.index(6)] for g in hits), 'half-grid implication')
    require(witness not in signatures[2], 'specific missing signature')
    return dict(grid=table, missing_from_half=len(signatures[4] - signatures[2]),
                missing_with_cover=len(feasible[4] - feasible[2]),
                witness=dict(four_times_W=75, four_times_c=-6,
                             masks_by_site=[sorted(s) for s in witness],
                             half_points_with_mask_at_five=len(hits)))


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
