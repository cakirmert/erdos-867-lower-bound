"""Complete a periodic lower-half construction and verify the resulting density."""
import argparse
from fractions import Fraction
from itertools import pairwise
from math import ceil, lcm
from pathlib import Path

from verify import Band, check_witness, construct, read_bands, verify_certificate, window_residues


def complete_table(lower):
    half = Fraction(1, 2)
    if any(b.right > half for b in lower):
        raise ValueError("The input must consist of lower-half bands")
    verify_certificate(lower)
    hazards = []
    cuts = {half, Fraction(1)}
    for band in lower:
        for length in range(2, 1 + int(1 / band.left)):
            left = max(half, length * band.left)
            right = min(1, length * band.right)
            if left < right:
                cuts.update((left, right))
                hazards.append((left, right, length * band.period, window_residues(band, length)))

    bands = list(lower)
    for left, right in pairwise(sorted(cuts)):
        active = [(p, residues) for a, b, p, residues in hazards if a <= left and right <= b]
        period = lcm(*(p for p, _ in active))
        keep = bytearray([1]) * period
        for p, residues in active:
            for r in residues:
                keep[r::p] = bytes(period // p)
        if not any(keep):
            continue
        # The first nonzero circular shift fixing the mask is its least period.
        period = (keep + keep).find(keep, 1)
        residues = frozenset(i for i, bit in enumerate(keep[:period]) if bit)
        if bands[-1].right == left and (bands[-1].period, bands[-1].residues) == (period, residues):
            left = bands.pop().left
        bands.append(Band(left, right, period, residues))
    return bands


def uniform_loss(bands):
    """Bound greedy deletions and rounding loss for a table with 2 lo >= hi in each row."""
    if any(2 * b.left < b.right for b in bands):
        raise ValueError("This deletion bound requires every band to end at or below twice its start")
    kmax = ceil(1 / bands[0].left) - 1
    subtree = [1] * len(bands)
    roots_and_descendants = 0
    for i in reversed(range(len(bands))):
        source = bands[i]
        for k in range(2, kmax + 1):
            targets = [subtree[j] for j, target in enumerate(bands) if
                       max(k * source.left, target.left) < min(k * source.right, target.right)]
            subtree[i] += (k - 1) * max(targets, default=0)
        if i + 1 == len(bands):
            continue
        for k in range(2, kmax + 1):
            for later in range(1, k):
                threshold = (k - later) * source.left + later * bands[i + 1].left
                roots_and_descendants += max(
                    (subtree[j] for j, b in enumerate(bands) if b.right > threshold), default=0)

    rounding = Fraction(0)
    for band in bands:
        p, size = band.period, len(band.residues)
        discrepancy = low = high = 0
        for j in range(1, p):
            discrepancy += p * (j in band.residues) - size
            low, high = min(low, discrepancy), max(high, discrepancy)
        rounding += Fraction(high - low + size, p)
    return roots_and_descendants, rounding


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, default=Path(__file__).with_name("extended_lower_rows.json"))
    parser.add_argument("--expect", type=Fraction)
    parser.add_argument("--at", type=int, nargs="+", default=[])
    parser.add_argument("--error", action="store_true", help="bound the additive loss at every endpoint")
    args = parser.parse_args()
    bands = complete_table(read_bands(args.rows))
    density, comparisons = verify_certificate(bands)
    if args.expect is not None and density != args.expect:
        raise ValueError(f"Expected {args.expect}, found {density}")
    print(f"{len(bands)} bands, {comparisons} residue comparisons, density {density}")
    if args.error:
        deletions, rounding = uniform_loss(bands)
        print(f"At most {deletions} deletions, rounding loss at most {rounding}, "
              f"uniform additive constant {ceil(deletions + rounding)}")
    for n in args.at:
        chosen = construct(bands, n)
        check_witness(chosen, n)
        print(f"N={n}, size={len(chosen)}")


if __name__ == "__main__":
    main()
