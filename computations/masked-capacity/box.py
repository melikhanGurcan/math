"""Preserve every contribution using one query at the largest total."""
from windows import Window, require


def reduce_query(window, b, p, q, low, high):
    """Return the effective instance and the one drop budget needed."""
    require(all(type(v) is int for v in (b, p, q, low, high)) and
            0 <= p <= q and 2 <= b-q <= b-p <= window.n and 0 <= low <= high,
            'range')
    used = window.used.bit_count()
    if high < max((b+1)//2, b-window.rank) or b-q > used:
        return window, q
    first = max(p, b-used)
    if first == p:
        return window, p
    z = sum(f for f, pair in window.bits.items()
            if f & window.z and not pair & ~window.used)
    return Window(window.n, window.e, window.h, z), first


def issue(n, e, h, z, b, p, q, low, high):
    instance, first = reduce_query(Window(n, e, h, z), b, p, q, low, high)
    return [instance.z, first, instance.issue(b-first, first, high)]
