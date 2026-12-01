# Bounds for Erdős problem 867

Choose integers from $1$ through $N$ and put them in increasing order. The rule is that the sum of any two or more consecutive entries must lie outside the chosen set. For instance, $\{1,2,4,5\}$ works. Its consecutive sums of length at least two are $3,6,9,7,11,12$, none of which was chosen. Let $a(N)$ be the maximum possible size of such a set.

**Theorem.** There is an absolute constant $C$ such that, for every positive integer $N$,

$$
a(N)\ \ge\ \frac{151247}{276480}\,N-C.
$$

Thus $\liminf_{N\to\infty}a(N)/N\ge 0.5470449942\ldots$. The construction improves the $13/24=0.5416666\ldots$ lower bound of Don Coppersmith and Steven Phillips by $1487/276480$, or approximately **0.538 percentage points**. A short modification of their original table already gives $1757/3240$. A separate finite calculation in the proof gives the explicit choice $C=90$. The exact extremal density remains open. The stronger coefficient is a guarantee across all endpoints, with a fixed additive loss. A maximizer at a particular endpoint can be larger.

## Upper bound

The upper-bound draft gives $a(N)\le (2669/4032)N+7/3+4(1+\lfloor\log_4 N\rfloor)$ for each positive $N$. The leading coefficient is **66.1954%**, compared with about **66.47%** in Coppersmith and Phillips. Start with the four local implications and the shallow-layer count in the first note. The second note uses eight-term sums to strengthen the count on deeper layers, and the final note gives the endpoint constant. Python and C++ independently check 741,440 transitions. The four shallow implications have Lean certificates. The general counting proof is in prose. [Shallow-layer argument](UPPER_BOUND.md) · [Propagation proof and verification commands](PROPAGATION.md) · [Endpoint constant](ENDPOINTS.md) · [Lean certificates](UpperLocal.lean)

## Background and proof

Erdős asked whether an admissible set could have at most $N/2+O(1)$ elements. Róbert Freud disproved that conjecture in 1993 with a construction of density $19/36$. Coppersmith and Phillips published their lower bound in 1996, along with an upper bound of $(2/3-1/512)N+O(\log N)$. This repository builds on their lower-bound construction. [Erdős problem 867 and bibliography](https://www.erdosproblems.com/867) · [Coppersmith and Phillips, *SIAM Journal on Discrete Mathematics* 9 (1996), 173–177](https://doi.org/10.1137/S0895480193244139)

The elementary improvement extends one interval of the original construction and removes six newly forbidden residue classes in a short interval near $N$. The stronger result uses 28 intervals. The proof explains how to check the residue calculations and why interactions between neighboring intervals cost only a constant number of elements. [Proof and construction](PROOF.md)

## Checking the calculations

From this repository, run the following with Python 3.10 or later. The checker uses only the standard library. It computes the density with exact fractions, tests every relevant overlap of intervals, and can construct explicit sets at any requested endpoint.

```sh
python3 verify.py elementary.json --expect 1757/3240
python3 verify.py certificate.json --expect 151247/276480 --at 192 10000 100000
```

The second command checks 41 interval and block-length combinations. It constructs sets of sizes 99, 5444 and 54686 at those three endpoints and checks their consecutive sums. Running the same command with `--at 1000000` constructs and checks a set of **547,018** integers. To reproduce the uniform additive constant, run `python3 finite_error.py`. The small-endpoint maxima are the subject of a separate pair of exhaustive searches. [Exact finite values, witnesses and search programs](https://gist.github.com/cakirmert/002ba580c447eb193f3c00d23d8d1525)

## Checking the formal proofs

The two lower-bound Lean files give a theorem for every $N$ using the definition `Erdos867.ConsecutiveSumFree` from Formal Conjectures. The final `#print axioms` command in each file reports `propext`, `Classical.choice` and `Quot.sound`. The proofs were checked with Lean 4.33.1 and the dependency versions fixed by Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [Formal Conjectures at the pinned revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

For a fresh Linux checkout with Git and Elan installed, start in this repository. The first dependency build may take time.

```sh
proof_dir=$(pwd)
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get Mathlib
lake build FormalConjectures/ErdosProblems/867.lean:olean
lake env lean "$proof_dir/Elementary.lean"
lake env lean "$proof_dir/LowerBound.lean"
```

## Credits and status

The constructions grew out of Table 1 of Coppersmith and Phillips. The Lean files adapt Genbox’s Apache-licensed formalization of the classical $13/24$ bound, including its treatment of boundary deletions. The Formal Conjectures project supplies the problem definition. The source headers and notices preserve the upstream attribution. [Genbox’s original formalization](https://github.com/lefttosolve2/open-math-agents/pull/1049) · [License](LICENSE) · [Attribution](NOTICE)

Published by `cakirmert`. OpenAI Codex (GPT-6), including Codex subagents, developed the modifications, wrote the exposition and code, and checked the constructions. The proof and reproducible calculations are public for independent review.
