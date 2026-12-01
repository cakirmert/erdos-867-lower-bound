# Replacing the 100-point trims by three points

This refinement uses the four symbolic certificates in [the symbolic checker](check_upper.py) and [the Lean proof terms](UpperLocal.lean). Write $y=2t+\epsilon$. A variable indexed by $(r,d)$ denotes membership of the integer $rt+d$. For any integer $t$, give every coordinate its true membership value. Different coordinates may take the same value or even denote the same integer. The generator creates sum clauses only within a single slope and a contiguous run of offsets, so every stated tuple is genuinely consecutive if its intermediate positions are absent. Every sum coordinate is identified by a formal affine identity that holds for every $t$. The symmetric pairs yielding a raw window value $2rt+d$ have form $rt+j,rt+d-j$ in the exact gap range. Their endpoints are in increasing order for every $t$. Each clause imposed by the absence of an unforced hole or of a designated center is therefore valid whenever the four raw windows lie in $[1,N]$. Neither injectivity across slopes nor a minimum $y$ occurs in this implication. This justifies using the four verified symbolic certificates at all of the anchors below.

Let $L=N/64$. Use family B with scales $1,4,6,24$ for $2L+3<y<8L/3-3$, and use family A with scales $1,3,4,12$ for $8L/3+3<y<4L-3$. All endpoints here are strict. In order of increasing scale, the integer windows about their scaled centers have offsets $[-2,3],[-4,4],[-3,4],[-5,7]$. The table gives open intervals containing every possible charged position in each case.

| Family and scale | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| B, 1 | $2L+1$ | $8L/3$ |
| B, 4 | $8L+8$ | $32L/3-8$ |
| B, 6 | $12L+15$ | $16L-14$ |
| B, 24 | $48L+67$ | $64L-65$ |
| A, 1 | $8L/3+1$ | $4L$ |
| A, 3 | $8L+5$ | $12L-5$ |
| A, 4 | $32L/3+9$ | $16L-8$ |
| A, 12 | $32L+31$ | $48L-29$ |

Thus the direct charges are in $J_2=(2L,4L]$, the middle charges in $J_1=(8L,16L]$, and the top charges in $J_0=(32L,64L]$. The interval inclusions are unconditional. An empty row contributes no charges.

In $J_2$ the direct window has six integer offsets and permits at most six choices of $y$. A forced center can receive only $y=s$ or $s-1$. In $J_1$ the A3 and B6 windows lie on opposite sides of $12L$. A3 permits at most three anchors because its nine offsets give exactly three of each residue modulo three, and B6 permits at most two because it has eight offsets. The B4 and A4 windows lie on opposite sides of $32L/3$. Their maxima are three and two respectively. A point in $J_1$ therefore receives at most six charges. In $J_0$ the A12 and B24 windows lie on opposite sides of $48L$. Of the thirteen integer offsets, at most two match modulo 12 and at most one modulo 24. This proves the top-layer bound of two.

The number of integers in any trimmed open interval is at least the original real length minus seven, including when it is empty. The two original lengths add to $2L$, hence $2L-14\le6u+2m$. Substituting $m\le3D+2L/21+6q$ and $|A|\le2N/3+2q-(u+D)$ proves for all positive integers $N$ that
$$
 |A|\le\frac{2669}{4032}N+\frac73+4\bigl(1+\lfloor\log_4N\rfloor\bigr).
$$

The exact-integer audit $\mathtt{trim\_three.py}$ enumerates all anchors and all their central and hole charges for each $1\le N\le4096$, and selected larger $N$ including 16001. The interval calculation above covers every $N$.
