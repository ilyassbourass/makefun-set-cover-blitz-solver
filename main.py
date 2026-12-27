import math
import os


def _minimum(n_elem, given_sets):
    whole = (1 << n_elem) - 1
    seen_any = 0
    for mask in given_sets:
        seen_any |= mask
    if seen_any != whole:
        return -1
    distinct = list(dict.fromkeys(m for m in given_sets if m))
    if whole in distinct:
        return 1
    distinct.sort(key=lambda m: (-m.bit_count(), m))
    kept = []
    kept_sizes = []
    for mask in distinct:
        size = mask.bit_count()
        buried = False
        for other, other_size in zip(kept, kept_sizes):
            if other_size == size:
                break
            if mask | other == other:
                buried = True
                break
        if not buried:
            kept.append(mask)
            kept_sizes.append(size)
    masks = kept
    n_masks = len(masks)

    freq_first = [0] * n_elem
    for mask in masks:
        rest = mask
        while rest:
            bit = rest & -rest
            freq_first[bit.bit_length() - 1] += 1
            rest ^= bit
    order_elems = sorted(range(n_elem), key=lambda e: (freq_first[e], e))
    new_index = [0] * n_elem
    for place, elem in enumerate(order_elems):
        new_index[elem] = place
    relabelled = []
    for mask in masks:
        shifted = 0
        rest = mask
        while rest:
            bit = rest & -rest
            shifted |= 1 << new_index[bit.bit_length() - 1]
            rest ^= bit
        relabelled.append(shifted)
    masks = relabelled
    masks.sort(key=lambda m: -m.bit_count())

    covering = [[] for _ in range(n_elem)]
    covering_pos = [[] for _ in range(n_elem)]
    union_cover = [0] * n_elem
    for pos, mask in enumerate(masks):
        rest = mask
        while rest:
            bit = rest & -rest
            elem = bit.bit_length() - 1
            covering[elem].append(mask)
            covering_pos[elem].append(pos)
            union_cover[elem] |= mask
            rest ^= bit
    freq = [len(x) for x in covering]
    sizes_desc = [m.bit_count() for m in masks]
    pref_sums = [0]
    for sz in sizes_desc:
        pref_sums.append(pref_sums[-1] + sz)
    low = 1
    while pref_sums[low] < n_elem:
        low += 1
    blocked_mask = 0
    pack_count = 0
    for elem in range(n_elem):
        if not union_cover[elem] & blocked_mask:
            blocked_mask |= 1 << elem
            pack_count += 1
    if pack_count > low:
        low = pack_count
    large_case = n_elem > 24 and n_masks > 24
    if large_case:
        left_over = whole
        dyn_count = 0
        while left_over:
            pick_elem = -1
            pick_key = None
            probe = left_over
            while probe:
                bit = probe & -probe
                elem = bit.bit_length() - 1
                probe ^= bit
                key = ((union_cover[elem] & left_over).bit_count(), freq[elem], elem)
                if pick_key is None or key < pick_key:
                    pick_key = key
                    pick_elem = elem
            dyn_count += 1
            left_over &= ~union_cover[pick_elem]
        if dyn_count > low:
            low = dyn_count
        for cap in (2, 3, 4):
            load = [0] * n_masks
            taken = 0
            for elem in range(n_elem):
                okay = True
                for pos in covering_pos[elem]:
                    if load[pos] >= cap:
                        okay = False
                        break
                if okay:
                    taken += 1
                    for pos in covering_pos[elem]:
                        load[pos] += 1
            cand_low = -(-taken // cap)
            if cand_low > low:
                low = cand_low
    widest_sizes = [covering[e][0].bit_count() for e in range(n_elem)]
    common = math.lcm(*set(widest_sizes))
    weight_total = 0
    for a in widest_sizes:
        weight_total += common // a
    frac_low = -(-weight_total // common)
    if frac_low > low:
        low = frac_low

    uncovered = whole
    high = 0
    biggest = sizes_desc[0]
    while uncovered:
        best_gain = -1
        best_mask = 0
        for mask in masks:
            gain = (mask & uncovered).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_mask = mask
                if gain == biggest:
                    break
        uncovered &= ~best_mask
        high += 1
    if low >= high:
        return high

    if large_case:
        elem_weight = [(1024 // a) * 8 // f for a, f in zip(widest_sizes, freq)]
        set_weight = {}
        for mask in masks:
            acc = 0
            rest = mask
            while rest:
                bit = rest & -rest
                acc += elem_weight[bit.bit_length() - 1]
                rest ^= bit
            set_weight[mask] = acc
        for elem in range(n_elem):
            covering[elem].sort(key=lambda m: (-set_weight[m], -m.bit_count(), m))

    top_size = sizes_desc[0]
    scan_lists = [()] * (top_size + 2)
    tally = [0] * (top_size + 2)
    for sz in sizes_desc:
        tally[sz] += 1
    running = 0
    reach = [0] * (top_size + 2)
    for sz in range(top_size, 0, -1):
        running += tally[sz]
        reach[sz] = running
    mask_tuple = tuple(masks)
    for need_sz in range(1, top_size + 1):
        scan_lists[need_sz] = mask_tuple[:reach[need_sz]]

    n_pref = len(pref_sums)
    pref2 = pref_sums[2] if n_pref > 2 else 1 << 30
    pref3 = pref_sums[3] if n_pref > 3 else 1 << 30

    def feasible(left, allowance, dead, cover_lists=covering, pref_sums=pref_sums,
                 scan_lists=scan_lists, top=top_size, npref=n_pref, pref2=pref2, pref3=pref3):
        if not left:
            return True
        use_dead = allowance >= 4
        seen_at = -1
        if use_dead:
            seen_at = dead.get(left, -1)
            if seen_at >= allowance:
                return False
        missing = left.bit_count()
        if allowance < npref and pref_sums[allowance] < missing:
            if use_dead and allowance > seen_at:
                dead[left] = allowance
            return False
        if allowance == 1:
            elem = (left & -left).bit_length() - 1
            for mask in cover_lists[elem]:
                if mask & left == left:
                    return True
            if use_dead and allowance > seen_at:
                dead[left] = allowance
            return False
        if allowance == 3:
            need = (missing + 2) // 3
            if need > top:
                return False
            best = 0
            for mask in scan_lists[need]:
                gain = (mask & left).bit_count()
                if gain > best:
                    best = gain
                    if best >= need:
                        break
            if best < need:
                return False
            elem = (left & -left).bit_length() - 1
            choices = []
            for mask in cover_lists[elem]:
                part = mask & left
                dominated = False
                for kept_part in choices:
                    if part | kept_part == kept_part:
                        dominated = True
                        break
                if not dominated:
                    choices.append(part)
            for part in choices:
                rest1 = left ^ part
                if not rest1:
                    return True
                miss1 = rest1.bit_count()
                if pref2 < miss1:
                    continue
                need2 = (miss1 + 1) // 2
                if need2 > top:
                    continue
                best2 = 0
                for mask in scan_lists[need2]:
                    gain2 = (mask & rest1).bit_count()
                    if gain2 > best2:
                        best2 = gain2
                        if best2 >= need2:
                            break
                if best2 < need2:
                    continue
                elem2 = (rest1 & -rest1).bit_length() - 1
                choices2 = []
                for mask in cover_lists[elem2]:
                    part2 = mask & rest1
                    dominated = False
                    for kept_part in choices2:
                        if part2 | kept_part == kept_part:
                            dominated = True
                            break
                    if not dominated:
                        choices2.append(part2)
                for part2 in choices2:
                    rest2 = rest1 ^ part2
                    if not rest2:
                        return True
                    elem3 = (rest2 & -rest2).bit_length() - 1
                    for mask in cover_lists[elem3]:
                        if mask & rest2 == rest2:
                            return True
            return False
        if allowance == 2:
            need = (missing + 1) // 2
            if need > top:
                return False
            best = 0
            for mask in scan_lists[need]:
                gain = (mask & left).bit_count()
                if gain > best:
                    best = gain
                    if best >= need:
                        break
            if best < need:
                return False
            elem = (left & -left).bit_length() - 1
            choices = []
            for mask in cover_lists[elem]:
                part = mask & left
                dominated = False
                for kept_part in choices:
                    if part | kept_part == kept_part:
                        dominated = True
                        break
                if not dominated:
                    choices.append(part)
            for part in choices:
                rest1 = left ^ part
                if not rest1:
                    return True
                elem2 = (rest1 & -rest1).bit_length() - 1
                for mask in cover_lists[elem2]:
                    if mask & rest1 == rest1:
                        return True
            return False
        if allowance == 4:
            need = (missing + 3) // 4
            if need > top:
                if allowance > seen_at:
                    dead[left] = allowance
                return False
            best = 0
            for mask in scan_lists[need]:
                gain = (mask & left).bit_count()
                if gain > best:
                    best = gain
                    if best >= need:
                        break
            if best < need:
                if allowance > seen_at:
                    dead[left] = allowance
                return False
            elem = (left & -left).bit_length() - 1
            choices = []
            for mask in cover_lists[elem]:
                part = mask & left
                dominated = False
                for kept_part in choices:
                    if part | kept_part == kept_part:
                        dominated = True
                        break
                if not dominated:
                    choices.append(part)
            choices.sort(key=int.bit_count, reverse=True)
            for part4 in choices:
                rest3 = left ^ part4
                if not rest3:
                    return True
                miss3 = rest3.bit_count()
                if pref3 < miss3:
                    continue
                need3 = (miss3 + 2) // 3
                if need3 > top:
                    continue
                best3 = 0
                for mask in scan_lists[need3]:
                    gain3 = (mask & rest3).bit_count()
                    if gain3 > best3:
                        best3 = gain3
                        if best3 >= need3:
                            break
                if best3 < need3:
                    continue
                elem3 = (rest3 & -rest3).bit_length() - 1
                choices3 = []
                for mask in cover_lists[elem3]:
                    part3 = mask & rest3
                    dominated = False
                    for kept_part in choices3:
                        if part3 | kept_part == kept_part:
                            dominated = True
                            break
                    if not dominated:
                        choices3.append(part3)
                for part3 in choices3:
                    rest2 = rest3 ^ part3
                    if not rest2:
                        return True
                    miss2 = rest2.bit_count()
                    if pref2 < miss2:
                        continue
                    need2 = (miss2 + 1) // 2
                    if need2 > top:
                        continue
                    best2 = 0
                    for mask in scan_lists[need2]:
                        gain2 = (mask & rest2).bit_count()
                        if gain2 > best2:
                            best2 = gain2
                            if best2 >= need2:
                                break
                    if best2 < need2:
                        continue
                    elem2 = (rest2 & -rest2).bit_length() - 1
                    choices2 = []
                    for mask in cover_lists[elem2]:
                        part2 = mask & rest2
                        dominated = False
                        for kept_part in choices2:
                            if part2 | kept_part == kept_part:
                                dominated = True
                                break
                        if not dominated:
                            choices2.append(part2)
                    for part2 in choices2:
                        rest1 = rest2 ^ part2
                        if not rest1:
                            return True
                        elem1 = (rest1 & -rest1).bit_length() - 1
                        for mask in cover_lists[elem1]:
                            if mask & rest1 == rest1:
                                return True
            if allowance > seen_at:
                dead[left] = allowance
            return False
        elem = (left & -left).bit_length() - 1
        choices = []
        for mask in cover_lists[elem]:
            part = mask & left
            dominated = False
            for kept_part in choices:
                if part | kept_part == kept_part:
                    dominated = True
                    break
            if not dominated:
                choices.append(part)
        choices.sort(key=int.bit_count, reverse=True)
        for part in choices:
            if feasible(left ^ part, allowance - 1, dead):
                return True
        if allowance > seen_at:
            dead[left] = allowance
        return False

    dead = {}
    for trial in range(low, high):
        if feasible(whole, trial, dead):
            return trial
    return high


def main():
    src_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    dst_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    entries = sorted(n for n in os.listdir(src_dir) if n.endswith(".in"))
    if not entries:
        entries = sorted(os.listdir(src_dir))
    src_name = entries[0]
    with open(os.path.join(src_dir, src_name), "rb") as fh:
        data = fh.read()
    values = list(map(int, data.split()))
    answers = []
    if values:
        pos = 1
        total_cases = values[0]
        single_bits = [1 << e for e in range(64)]
        for _case in range(total_cases):
            n_u = values[pos]
            n_m = values[pos + 1]
            pos += 2
            subsets = []
            for _s in range(n_m):
                width = values[pos]
                pos += 1
                mask = 0
                for _off in range(width):
                    mask |= single_bits[values[pos + _off]]
                pos += width
                subsets.append(mask)
            answers.append(str(_minimum(n_u, subsets)))
    os.makedirs(dst_dir, exist_ok=True)
    stem = src_name[:-3] if src_name.endswith(".in") else src_name
    out_bytes = "".join(line + "\n" for line in answers).encode()
    with open(os.path.join(dst_dir, stem + ".out"), "wb") as fh:
        fh.write(out_bytes)


if __name__ == "__main__":
    main()
