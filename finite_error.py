"""Compute a uniform additive loss for the 28-interval construction."""
from fractions import Fraction
from math import ceil, lcm
from pathlib import Path

from verify import read_bands, verify_certificate


def deletion_bound(bands):
    # The proof classifies a skipped point by the first band in its witness.
    assert bands[0].left == Fraction(1, 6)
    for boundary in (Fraction(1, 3), Fraction(1, 2)):
        assert all(not b.left < boundary < b.right for b in bands)
    primary = secondary = 0
    for first, following in zip(bands, bands[1:]):
        for length in range(2, 6):
            for on_right in range(1, length):
                lower = (length - on_right) * first.left + on_right * following.left
                primary += lower < 1
                secondary += lower < Fraction(1, 2)
    return primary, secondary


def raw_discrepancy(bands, density):
    # At a common period, both endpoints of every band move by a multiple of its modulus.
    period = lcm(*[(x / b.period).denominator for b in bands for x in (b.left, b.right)])
    tables = []
    for b in bands:
        partial = [0]
        for j in range(1, b.period):
            partial.append(partial[-1] + (j in b.residues))
        tables.append((b.left.numerator, b.left.denominator, b.right.numerator,
                       b.right.denominator, b.period, len(b.residues), partial))

    worst = at = 0
    for n in range(period):
        count = 0
        for an, ad, bn, bd, modulus, size, partial in tables:
            left, lo = divmod(an * n // ad, modulus)
            right, hi = divmod(bn * n // bd, modulus)
            count += (right - left) * size + partial[hi] - partial[lo]
        scaled = count * density.denominator - density.numerator * n
        if scaled < worst:
            worst, at = scaled, n
    return period, at, Fraction(worst, density.denominator)


def main():
    bands = read_bands(Path(__file__).with_name("certificate.json"))
    density, _ = verify_certificate(bands)
    primary, secondary = deletion_bound(bands)
    period, at, minimum = raw_discrepancy(bands, density)
    loss = primary + secondary - minimum
    print(f"Maximum boundary deletions {primary}, additional deletions {secondary}")
    print(f"Raw rounding discrepancy at least {minimum}; attained at N={at} in period {period}")
    print(f"Uniform additive loss {loss} < {ceil(loss)}")
    assert (primary, secondary, period, at, minimum) == (69, 6, 829440, 56042, Fraction(-2003867, 138240))
    assert density == Fraction(151247, 276480) and loss < 90


if __name__ == "__main__":
    main()
