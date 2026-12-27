import math
import os
import sys


def _minimum_cover_size(n_elem, given):
    everything = (1 << n_elem) - 1
    reachable = 0
    for bits in given:
        reachable |= bits
    if reachable != everything:
        return -1

    unique = []
    seen = set()
    for bits in given:
        if bits and bits not in seen:
            seen.add(bits)
            unique.append(bits)
    if everything in seen:
        return 1

    # Larger sets first; a set contained in one already kept can be dropped,
    # since swapping it for the larger set never hurts a cover.
    unique.sort(key=lambda z: z.bit_count(), reverse=True)
    useful = []
    for cand in unique:
        swallowed = False
        for kept_bits in useful:
            if cand | kept_bits == kept_bits:
                swallowed = True
                break
        if not swallowed:
            useful.append(cand)

    # Sets covering each element, inheriting the size ordering above.
    sets_of = [[] for _ in range(n_elem)]
    union_of = [0] * n_elem
    for pos, bits in enumerate(useful):
        probe = bits
        while probe:
            low = probe & -probe
            elem = low.bit_length() - 1
            sets_of[elem].append(pos)
            union_of[elem] |= bits
            probe ^= low

    rare_first = sorted(range(n_elem), key=lambda e: (len(sets_of[e]), e))

    descending_sizes = sorted((b.bit_count() for b in useful), reverse=True)
    size_prefix = [0]
    for sz in descending_sizes:
        size_prefix.append(size_prefix[-1] + sz)
    lower = 1
    while size_prefix[lower] < n_elem:
        lower += 1

    # Pairwise disjoint (in terms of shared sets) elements need distinct sets.
    blocked = 0
    packed = 0
    for elem in rare_first:
        if not (blocked >> elem) & 1:
            packed += 1
            blocked |= union_of[elem]
    if packed > lower:
        lower = packed

    # Relaxed packings: take elements greedily (rarest first) while keeping
    # every set's load below a cap.  A cover by k sets then needs
    # k * cap >= taken, because no set holds more than cap chosen elements.
    for cap in (2, 3, 4):
        load = [0] * len(useful)
        taken = 0
        for elem in rare_first:
            idxs = sets_of[elem]
            if all(load[i] < cap for i in idxs):
                taken += 1
                for i in idxs:
                    load[i] += 1
        bound_cap = (taken + cap - 1) // cap
        if bound_cap > lower:
            lower = bound_cap

    # A second disjoint packing, built greedily: repeatedly take the element
    # whose union of covering sets blocks the fewest remaining elements.
    leftovers = everything
    packed_dyn = 0
    while leftovers:
        chosen_elem = -1
        chosen_key = None
        probe = leftovers
        while probe:
            low_bit = probe & -probe
            cand_elem = low_bit.bit_length() - 1
            key = ((union_of[cand_elem] & leftovers).bit_count(),
                   len(sets_of[cand_elem]), cand_elem)
            if chosen_key is None or key < chosen_key:
                chosen_key = key
                chosen_elem = cand_elem
            probe ^= low_bit
        packed_dyn += 1
        leftovers &= ~union_of[chosen_elem]
    if packed_dyn > lower:
        lower = packed_dyn

    # Fractional dual bound.  Give element e weight 1 / a_e, where a_e is the
    # largest size of a set covering e.  Any single set S then has total
    # weight at most |S| / |S| = 1 (each a_e >= |S| for e in S), so a cover
    # needs at least the total weight, rounded up.  Use an exact integer
    # scale (the lcm of the distinct a_e values) unless it grows too large.
    widest = [max(useful[i].bit_count() for i in sets_of[e])
              for e in range(n_elem)]
    scale = 1
    scale_ok = True
    for val in set(widest):
        scale = scale * val // math.gcd(scale, val)
        if scale > 10 ** 30:
            scale_ok = False
            break
    if scale_ok:
        weighted = 0
        for val in widest:
            weighted += scale // val
        bound_frac = -(-weighted // scale)
        if bound_frac > lower:
            lower = bound_frac

    # Greedy cover as an initial upper bound.
    remaining = everything
    upper = 0
    while remaining:
        best_gain = -1
        best_bits = 0
        for bits in useful:
            gain = (bits & remaining).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_bits = bits
        remaining &= ~best_bits
        upper += 1
    if lower >= upper:
        return upper

    cover_sets = [[useful[i] for i in idxs] for idxs in sets_of]

    def first_open(rem):
        for elem in rare_first:
            if (rem >> elem) & 1:
                return elem
        return -1

    def feasible(rem, allowance, dead):
        if not rem:
            return True
        known = dead.get(rem)
        if known is not None and known >= allowance:
            return False
        missing = rem.bit_count()
        if allowance < len(size_prefix) and size_prefix[allowance] < missing:
            dead[rem] = allowance
            return False
        if allowance == 1:
            elem = first_open(rem)
            for bits in cover_sets[elem]:
                if bits & rem == rem:
                    return True
            dead[rem] = allowance
            return False
        # One set must clear at least the average share of what is left.
        quota = (missing + allowance - 1) // allowance
        top_gain = 0
        for bits in useful:
            gain = (bits & rem).bit_count()
            if gain > top_gain:
                top_gain = gain
                if top_gain >= quota:
                    break
        if top_gain < quota:
            dead[rem] = allowance
            return False
        elem = first_open(rem)
        gains = []
        for bits in cover_sets[elem]:
            gain = bits & rem
            weaker = False
            for kept_gain in gains:
                if gain | kept_gain == kept_gain:
                    weaker = True
                    break
            if not weaker:
                gains.append(gain)
        gains.sort(key=lambda z: z.bit_count(), reverse=True)
        if allowance == 2:
            # With two sets left, the second set must finish the job alone;
            # test that directly instead of recursing into the size-1 case.
            for gain in gains:
                rest = rem ^ gain
                if not rest:
                    return True
                elem2 = first_open(rest)
                for bits2 in cover_sets[elem2]:
                    if bits2 & rest == rest:
                        return True
            dead[rem] = allowance
            return False
        for gain in gains:
            if feasible(rem ^ gain, allowance - 1, dead):
                return True
        dead[rem] = allowance
        return False

    dead_ends = {}
    for trial in range(lower, upper):
        if feasible(everything, trial, dead_ends):
            return trial
    return upper


def main():
    src_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    dst_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = sorted(n for n in os.listdir(src_dir) if n.endswith(".in"))
    if not names:
        names = sorted(os.listdir(src_dir))
    src_name = names[0]
    with open(os.path.join(src_dir, src_name), "rb") as fh:
        numbers = list(map(int, fh.read().split()))
    results = []
    if numbers:
        cursor = 1
        for _ in range(numbers[0]):
            n_elem = numbers[cursor]
            n_sets = numbers[cursor + 1]
            cursor += 2
            masks = []
            for _s in range(n_sets):
                width = numbers[cursor]
                cursor += 1
                mask = 0
                for off in range(width):
                    mask |= 1 << numbers[cursor + off]
                cursor += width
                masks.append(mask)
            results.append(str(_minimum_cover_size(n_elem, masks)))
    os.makedirs(dst_dir, exist_ok=True)
    stem = src_name[:-3] if src_name.endswith(".in") else src_name
    payload = "".join(line + "\n" for line in results).encode()
    with open(os.path.join(dst_dir, stem + ".out"), "wb") as fh:
        fh.write(payload)


if __name__ == "__main__":
    main()
