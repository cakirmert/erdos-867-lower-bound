"""Verify the finite residue certificate for a consecutive-sum-free construction."""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from pathlib import Path


@dataclass(frozen=True)
class Band:
    left: Fraction
    right: Fraction
    period: int
    residues: frozenset[int]


def read_bands(path: Path) -> list[Band]:
    bands = []
    previous_end = Fraction(0)
    for left, right, period, residues in json.loads(path.read_text(encoding="utf-8")):
        band = Band(Fraction(left), Fraction(right), period, frozenset(residues))
        if not (0 < band.left < band.right <= 1 and previous_end <= band.left):
            raise ValueError(f"Unordered or invalid interval {left}, {right}")
        if type(period) is not int or period <= 0 or not residues:
            raise ValueError(f"Invalid period or empty band at {left}")
        if sorted(band.residues) != residues or any(type(r) is not int or not 0 <= r < period for r in residues):
            raise ValueError(f"Invalid residue list at {left}")
        bands.append(band)
        previous_end = band.right
    if not bands:
        raise ValueError("Empty certificate")
    return bands


def window_residues(band: Band, length: int) -> set[int]:
    """Sums of all length-k cyclic windows in one period, modulo k times the period."""
    residues = sorted(band.residues)
    count = len(residues)
    vals = [residues[j % count] + band.period * (j // count) for j in range(count + length - 1)]
    modulus = length * band.period
    return {sum(vals[j:j + length]) % modulus for j in range(count)}


def verify_certificate(bands: list[Band]) -> tuple[Fraction, int]:
    comparisons = 0
    for i, source in enumerate(bands):
        length = 2
        while length * source.left < 1:
            possible = window_residues(source, length)
            for j, target in enumerate(bands):
                if max(length * source.left, target.left) >= min(length * source.right, target.right):
                    continue
                divisor = gcd(length * source.period, target.period)
                if {v % divisor for v in possible} & {r % divisor for r in target.residues}:
                    raise ValueError(f"Collision from band {i + 1} to {j + 1}, length {length}")
                comparisons += 1
            length += 1
    density = sum((b.right - b.left) * len(b.residues) / b.period for b in bands)
    return density, comparisons


def construct(bands: list[Band], n: int) -> list[int]:
    if n < 0:
        raise ValueError("The endpoint must be nonnegative")
    chosen = []
    forbidden = set()
    suffix_sums = []
    for band in bands:
        for x in range(int(n * band.left) + 1, int(n * band.right) + 1):
            if x % band.period not in band.residues or x in forbidden:
                continue
            new_sums = [x + s for s in suffix_sums if x + s <= n]
            forbidden.update(new_sums)
            suffix_sums = [x] + new_sums
            chosen.append(x)
    return chosen


def check_witness(chosen: list[int], n: int) -> None:
    members = set(chosen)
    if chosen != sorted(members) or any(x < 1 or x > n for x in chosen):
        raise ValueError("The constructed set has invalid elements")
    # Independent of the suffix update used by construct().
    prefix = [0]
    for x in chosen:
        prefix.append(prefix[-1] + x)
    for first in range(len(chosen) - 1):
        for end in range(first + 2, len(prefix)):
            total = prefix[end] - prefix[first]
            if total > n:
                break
            if total in members:
                raise ValueError(f"Consecutive sum {total} belongs to the witness")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--expect", type=Fraction, help="check the exact density as a fraction")
    parser.add_argument("--at", type=int, nargs="+", default=[], metavar="N", help="construct and verify a finite set")
    parser.add_argument("--print-witness", action="store_true", help="print the chosen integers for each N")
    args = parser.parse_args()
    bands = read_bands(args.certificate)
    density, checks = verify_certificate(bands)
    if args.expect is not None and density != args.expect:
        raise ValueError(f"Expected {args.expect}, found {density}")
    print(f"{len(bands)} bands, {checks} residue checks, density {density}")
    for n in args.at:
        chosen = construct(bands, n)
        check_witness(chosen, n)
        print(f"N={n}, size={len(chosen)}")
        if args.print_witness:
            print(" ".join(map(str, chosen)))


if __name__ == "__main__":
    main()
