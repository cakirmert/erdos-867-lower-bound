# The construction

Write $a(N)$ for the largest size of a consecutive-sum-free subset of $\{1,\ldots,N\}$. An interval of consecutive entries refers to their positions in the sorted set. Gaps between their integer values are allowed.

## A small modification of the 1996 construction

Table 1 of Coppersmith and Phillips specifies residue classes on intervals whose endpoints are fixed fractions of $N$. Write all interval endpoints below as fractions of $N$. Their first occupied interval is $(1/5,2/9]$, on which the selected residues modulo $16$ are

$$
0,1,2,5,6,8,10,11,14,15.
$$

Extend this interval to the left, starting at $16/81$. The added interval $(16/81,1/5]$ has width $1/405$. Its ten residue classes add density $10/(16\cdot405)=1/648$. The old interval and its extension form one uninterrupted periodic sequence.

For block lengths $k=2,3,4$, the newly exposed parts of the sum ranges and the corresponding destination intervals are as follows. The rest of each range was already tested by the original table.

| Terms $k$ | New part of the range | Original destination interval | Destination period |
| --- | --- | --- | --- |
| 2 | $(32/81,2/5]$ | $(3/8,4/9]$ | 32 |
| 3 | $(16/27,3/5]$ | $(16/27,2/3]$ | 8 |
| 4 | $(64/81,4/5]$ | $(3/4,8/9]$ | 64 |

In each case the cyclic $k$-term sums of the displayed mask already avoid the allowed destination residues. A five-term sum is new. Starting at the ten possible positions in one period gives the following residues modulo $80$.

$$
0,7,14,22,31,40,49,58,66,73.
$$

Such a sum can lie in the set only in $(80/81,1]$. The original table omits $2\bmod 4$ there, which already excludes $14,22,58,66$. Delete the other six classes in that last interval. This costs $6/(80\cdot81)=1/1080$. Six or more terms from the extended first band sum to more than $N$. The table begins above $16N/81$, so the same holds throughout. The density after these changes is

$$
\frac{13}{24}+\frac1{648}-\frac1{1080}
=\frac{13}{24}+\frac1{1620}
=\frac{1757}{3240}.
$$

The handling of blocks crossing interval boundaries is given below. The entire modified table and the separate Lean proof are available alongside the stronger construction. [Elementary table](elementary.json) · [Elementary theorem](Elementary.lean) · [Original paper](https://doi.org/10.1137/S0895480193244139)

## A 28-interval construction

The stronger construction uses additional intervals below $N/5$ and coordinates their residue classes with those farther up the range. One way to choose compatible classes on successive intervals starts with the increasing sequence of integers $b_i$ accepted by one periodic mask. The sums of adjacent pairs $s_i=b_i+b_{i+1}$ are forbidden. The numbers $e_i=b_i+b_{i+2}$ satisfy

$$
s_i<e_i<s_{i+1},
\qquad
e_i+e_{i+1}=b_i+b_{i+1}+b_{i+2}+b_{i+3}.
$$

Thus the $e_i$ avoid all adjacent-pair sums, and excluding adjacent-pair sums of the $e_i$ can reuse exclusions already imposed by four-term sums of the $b_i$. This observation guides the choice of masks. For the proof only the published masks and the interval checks are needed.

Each row of the certificate is $(u,v,p,R)$ and selects the integers $x$ with $uN<x\le vN$ and $x\bmod p\in R$. The 28 disjoint intervals with these masks have total density

$$
\sum_{(u,v,p,R)}(v-u)\frac{|R|}{p}=\frac{151247}{276480}.
$$

Each occupied residue class on one interval contributes $(v-u)N/p+O(1)$ candidate integers. There are finitely many rows and residue classes independent of $N$, so the candidate set has size $151247N/276480+O(1)$. [Complete 28-row certificate](certificate.json)

## Internal blocks

For a fixed source interval $(u,v]$ with period $p$, list the sorted integers accepted by its mask and extend the list periodically in both directions. The sum of $k$ consecutive entries increases by $kp$ when all $k$ entries are translated by $p$. All attainable residues modulo $kp$ can therefore be obtained by starting at each selected position in a single period. A sum from $k$ entries in the source lies in $(kuN,kvN]$.

Consider a destination interval $(u',v']$ with period $q$. If $(ku,kv]$ and $(u',v']$ intersect, compare the attainable sum residues with the accepted destination residues modulo $\gcd(kp,q)$. If they are disjoint, no internal $k$-term block can sum to an accepted integer in that destination. Once $ku\ge1$, every such sum exceeds $N$. Exact arithmetic verifies all 41 required comparisons for the stronger table and all 15 for the elementary table. [Certificate checker](verify.py)

## Blocks crossing a boundary

Let $T_N$ be the candidate set. Process it from least to greatest. Skip a candidate exactly when it is a sum of two or more consecutive entries already kept. Call the resulting set $A_N$. A sum of at least two positive entries is larger than each summand, so this procedure makes $A_N$ consecutive-sum-free.

Here is why only a bounded number of candidates are skipped, independently of $N$. Let $\alpha>0$ be the smallest normalized left endpoint, and take $K=\lfloor 1/\alpha\rfloor$. A block whose sum is at most $N$ contains at most $K$ entries. For each skipped candidate $z$, fix one witnessing block of consecutive entries of $A_N$ summing to $z$. Its entries stay consecutive in the final set, since all later insertions exceed $z$.

* If the block meets multiple source intervals, assign $z$ to an interval boundary separating two of its entries.
* If the block lies inside one interval, it must straddle an earlier skipped candidate $d$. Otherwise its entries were consecutive candidates in that interval, which the internal checks rule out. Assign $z$ to one such $d$.

For a fixed cut or skipped candidate, at most $k-1$ consecutive blocks of length $k$ straddle that position. Every block has only one sum. A parent consequently has at most $\sum_{k=2}^{K}(k-1)$ children. In a step from a skipped candidate $d$ to a child $z$, at least one summand exceeds $d$ and each other summand exceeds $\alpha N$, so $z>d+\alpha N$. All skipped candidates are at most $N$. Each chain therefore has bounded length, and tracing parents backwards ends at one of finitely many interval boundaries. Bounded branching and bounded depth give a constant upper bound on the total number of skipped candidates. Thus $|A_N|\ge |T_N|-O(1)$, proving both density statements.

The formal proofs take an alternative route through the boundary step. They work first at multiples of a common scale, use aligned half-open intervals, bound four successive rounds of deletions, and pass to arbitrary endpoints by rounding down to the preceding multiple. Both the half-open endpoint convention and rounding change the count by at most a constant independent of $N$. The theorem for the stronger coefficient is `Erdos867.consecutive_sum_free_151247_276480`. [Formal proof](LowerBound.lean)

## A numerical guarantee at every endpoint

For the 28-interval table one may take **$C=90$**. Every summand exceeds $N/6$, so every skipped candidate exceeds $N/3$, and a witnessing block has at most five entries. The table has boundaries at $N/3$ and $N/2$.

First count skipped candidates witnessed by a block meeting more than one interval. Suppose its first entry lies in interval $i$ and exactly $r$ of its $k$ terms lie in later intervals. For given $i,k,r$ there is at most one such consecutive block of the final set, since it must straddle the cut after interval $i$ with exactly $r$ terms to its right. If $a_i,a_{i+1}$ are the consecutive normalized left endpoints, the sum exceeds $((k-r)a_i+r a_{i+1})N$. Summing over the possibilities with this expression below $N$ gives at most 69 skipped candidates of this type. Only six of these triples $(i,k,r)$ can have sum at most $N/2$.

A skipped candidate witnessed entirely inside one interval must straddle an earlier skipped point in that interval. A point above $N/2$ cannot have such a child, since both summands in its interval exceed $N/2$. For a skipped point between $N/3$ and $N/2$, its interval lies above $N/3$. Its only possible child is the sum of the two consecutive retained neighbors straddling it. This child exceeds $2N/3$ and cannot itself have a child. In particular every skipped point at most $N/2$ comes from a block meeting more than one interval. At most six secondary deletions are therefore possible, for a total of 75.

Write $T_N$ for the candidate set before deletion and $d=151247/276480$. The rounding error $|T_N|-dN$ repeats with period 829440, because increasing $N$ by that amount moves every interval endpoint by a multiple of its period. Counting each residue class up to the two endpoints gives minimum $-2003867/138240$ over a full period, attained at $N=56042$. The script checks this finite count with integer arithmetic. It follows that

$$
a(N)\ge dN-\left(75+\frac{2003867}{138240}\right)> dN-90
$$

for every nonnegative integer $N$. The explicit constant follows from this counting argument and its finite enumeration. The main Lean theorem proves the same leading coefficient with a larger constant. [Uniform-error calculation](finite_error.py)
