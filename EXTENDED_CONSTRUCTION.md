# A 54.839% construction

For every positive integer $N$, the maximum size $a(N)$ of a consecutive-sum-free subset of $\{1,\ldots,N\}$ satisfies

$$
a(N)\ge \frac{630431243}{1149603840}N-844.
$$

At $N=1{,}000{,}000$ the construction gives **548,121** elements. The previous table in this repository gives 547,018. Both sizes refer to specific sets and are lower bounds on the maximum.

## The table

The 32 input rows describe the lower half of the set. Each row gives rational endpoints $(u,v]$, a period $p$, and a list $R$ of selected residues. It contributes the integers $uN<x\le vN$ with $x\bmod p\in R$. The search changed masks at related scales and inserted sparse masks in previously empty intervals as far down as $N/12$. [Lower-half rows](extended_lower_rows.json)

To complete the upper half, take each cyclic block of $k$ terms of each lower row. Its sums lie in $(kuN,kvN]$ and repeat modulo $kp$. Subdivide $(1/2,1]$ at the scaled endpoints and retain every residue not excluded by any active sum class. Two members of the upper half already sum to more than $N$. The full table has 56 rows. The checker verifies all 176 source-length-destination comparisons and computes the density by summing $(v-u)|R|/p$ exactly. [Table generator](extend_table.py) · [Residue and witness checker](verify.py)

The previous proof shows why, after the internal comparisons pass, deleting forbidden candidates in increasing order costs only a bounded number of elements. Here is an explicit bound for this table. [General construction proof](PROOF.md)

## Uniform loss at the boundaries

Every summand exceeds $N/12$, so a violating block has at most 11 terms. Choose a witnessing block of the final retained sequence for each rejected candidate. If the block crosses rows, call its target a root. Otherwise the block straddles a previously rejected point in the same row, since the internal comparisons exclude a block of consecutive unaltered candidates. Assign the target to one such point as its child.

Let $T_i$ bound the number of rejected points descended from a point in row $i$, including the point itself. Child blocks of length $k$ inside row $i$ reach only destination rows meeting $(ku_i,kv_i]$. Every such row is later than $i$, because the table satisfies $2u_i\ge v_i$. There are at most $k-1$ length-$k$ consecutive blocks straddling a fixed point. Thus we can compute $T_i$ backwards as one plus the sum over $k$ of $k-1$ times the largest $T_j$ among those destinations, using zero for an empty list.

A root block with $k-r$ entries in its first row $i$ and $r$ in later rows is determined by $i,k,r$. It uses the last $k-r$ retained entries of that row and the first $r$ after it. Its target exceeds $((k-r)u_i+r u_{i+1})N$. Summing the largest $T_j$ for rows whose right endpoint exceeds that threshold over all $i,k,r$ gives at most **565** deletions including descendants.

For a row of density $s=|R|/p$, write $F(t)=\#\{0<x\le t:x\bmod p\in R\}-st$. The rounding error on its interval is $F(vN)-F(uN)$. The function repeats with period $p$ and decreases at rate $s$ between consecutive integers. Its oscillation is at most the difference of its largest and smallest integer values over one period, plus $s$. Summing those bounds gives $420389/1512$. Adding 565 and rounding up gives the stated constant 844.

## Reproduction

```sh
python extend_table.py --expect 630431243/1149603840 --error --at 20000 100000 1000000
```

The command constructs and independently checks admissible sets of sizes 10,884, 54,703, and 548,121. It uses only Python's standard library. The construction extends the interval method of Coppersmith and Phillips and was developed and verified with OpenAI Codex and Codex subagents. The stronger coefficient has an exact arithmetic certificate and the boundary proof above. The existing Lean file certifies the earlier coefficient. [Coppersmith and Phillips (1996)](https://doi.org/10.1137/S0895480193244139) · [Earlier Lean proof](LowerBound.lean)
