"""Verify the finite local alternative used in the upper bound for Erdős problem 867.

An integer position is stored as the pair (c,b) representing c*t+b, where
y=2*t+parity. The constructed formulas work for every sufficiently large t.
Only the Python standard library is needed.
"""
from collections import Counter, defaultdict
from itertools import combinations, groupby
from pathlib import Path
import re

OFFSETS = ((-2, 3), (-4, 4), (-3, 4), (-5, 7))


class LocalFormula:
    def __init__(self):
        self.positions = {}
        self.clauses = []
        self.variables = 0

    def new_variable(self):
        self.variables += 1
        return self.variables

    def member(self, slope, offset):
        key = (slope, offset)
        if key not in self.positions:
            self.positions[key] = self.new_variable()
        return self.positions[key]

    def forcing_pair(self, slope, hole_offset, left):
        """One possible pair at half the slope of a forced hole."""
        right = hole_offset - left
        assert slope % 2 == 0 and left < right
        term = self.new_variable()
        a = self.member(slope // 2, left)
        b = self.member(slope // 2, right)
        self.clauses.extend([(-term, a), (-term, b)])
        for k in range(left + 1, right):
            self.clauses.append((-term, -self.member(slope // 2, k)))
        return term

    def assume_no_unforced_holes(self, slope, start, end):
        for z in range(start, end + 1):
            for other in range(start, end + 1):
                if z == other:
                    continue
                gap = abs(z - other) - 1
                first_left = (z - gap + 1) // 2
                last_left = (z - 1) // 2
                terms = [self.forcing_pair(slope, z, left)
                         for left in range(first_left, last_left + 1)]
                self.clauses.append((self.member(slope, z),
                                     self.member(slope, other), *terms))

    def forbid_center(self, slope, offset):
        self.clauses.append((self.member(slope, offset - 1),
                             -self.member(slope, offset),
                             self.member(slope, offset + 1)))

    def forbid_consecutive_sums(self, lengths):
        offsets_by_slope = defaultdict(list)
        for slope, offset in sorted(self.positions):
            offsets_by_slope[slope].append(offset)
        for slope, offsets in offsets_by_slope.items():
            # A gap between known membership variables could hide an element.
            for _, run in groupby(enumerate(offsets), key=lambda item: item[1] - item[0]):
                interval = [v for _, v in run]
                for length in lengths:
                    for summands in combinations(interval, length):
                        target = (length * slope, sum(summands))
                        if target not in self.positions:
                            continue
                        clause = [-self.positions[slope, v] for v in summands]
                        clause.append(-self.positions[target])
                        clause.extend(self.positions[slope, v]
                                      for v in range(summands[0], summands[-1] + 1)
                                      if v not in summands)
                        self.clauses.append(tuple(clause))


def local_formula(parity, a, b, lengths):
    windows = [(m, left, right) for m, (left, right) in zip((1, a, b, a*b), OFFSETS)]
    formula = LocalFormula()
    # Fix the variable order shared with the two Lean proof terms.
    for multiple, left, right in windows:
        for offset in range(multiple * parity + left, multiple * parity + right + 1):
            formula.member(2 * multiple, offset)
    for multiple, left, right in windows:
        slope = 2 * multiple
        offset = multiple * parity
        formula.assume_no_unforced_holes(slope, offset + left, offset + right)
    for j in (0, 1):
        formula.forbid_center(2, parity + j)
    formula.forbid_consecutive_sums(lengths)
    return formula


def satisfiable(clauses):
    """Exhaust both Boolean values after propagating all forced literals."""
    while clauses:
        if any(not c for c in clauses):
            return False
        forced = {c[0] for c in clauses if len(c) == 1}
        if not forced:
            break
        if any(-literal in forced for literal in forced):
            return False
        clauses = [tuple(literal for literal in c if -literal not in forced)
                   for c in clauses if all(literal not in forced for literal in c)]
    if not clauses:
        return True
    shortest = min(map(len, clauses))
    freq = Counter(abs(literal) for c in clauses if len(c) == shortest for literal in c)
    variable = max(freq, key=freq.get)
    return satisfiable(clauses + [(variable,)]) or satisfiable(clauses + [(-variable,)])


def check_lean_premises(formula, theorem, lean_source):
    start = lean_source.index(f"theorem {theorem} ")
    finish = lean_source.index(" : False :=", start)
    premises = lean_source[start:finish].splitlines()[1:]
    literal = re.compile(r"\((¬ )?p (\d+)\)")
    names = set()
    roots = []
    for line in premises:
        match = re.fullmatch(r"    \(h(\d+) : (.+)\)", line)
        if not match:
            raise ValueError(f"Unrecognized premise: {line}")
        index = int(match[1])
        values = tuple(-int(v) if neg else int(v) for neg, v in literal.findall(match[2]))
        expected_text = " ∨ ".join([f"(¬ p {-v})" if v < 0 else f"(p {v})" for v in values] + ["False"])
        if match[2] != expected_text or not 1 <= index <= len(formula.clauses):
            raise ValueError(f"Invalid clause in {theorem}: {index}")
        if formula.clauses[index - 1] != values or index in names:
            raise ValueError(f"Incorrect clause in {theorem}: {index}")
        names.add(index)
        roots.append(values)
    if not names:
        raise ValueError(f"No premises in {theorem}")
    return roots


def main():
    source = Path(__file__).with_name("UpperLocal.lean").read_text(encoding="utf-8")
    for a, b, lengths in ((3, 4, (2, 3, 4)), (4, 6, (2, 3, 4, 6))):
        for parity, name in enumerate(("even", "odd")):
            formula = local_formula(parity, a, b, lengths)
            theorem = f"window_{a}_{b}_{name}"
            roots = check_lean_premises(formula, theorem, source)
            if satisfiable(roots):
                raise ValueError(f"The premises admit a countermodel for {theorem}")
            print(f"{theorem}: {formula.variables} variables, {len(formula.clauses)} clauses, "
                  f"{len(roots)} verified premises give a contradiction")


if __name__ == "__main__":
    main()
