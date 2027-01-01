# Four colors on 64 points

**Theorem.** If the nonempty subsets of a 64-element set are colored with four colors, there are disjoint nonempty sets $X,Y$ with $X,Y,X\cup Y$ all of the same color. In other words, $FU_2(4)\le64$.

The [previous certificate](https://github.com/daniel-munro/leaps-in-bounds/blob/09a7de130bd54a19e5eb91fc6967d5f35ddcc28c/certificates/finite-unions/finite-unions-2-4-upper-65.yml) gave 65. The [lower bound](https://github.com/daniel-munro/leaps-in-bounds/blob/09a7de130bd54a19e5eb91fc6967d5f35ddcc28c/certificates/finite-unions/finite-unions-2-4-lower-45.yml) is 45. We do not determine the exact value. This is a comparison of independently replayable certificates in that repository. A [later calculation](OneSpare.md) gives 63 with the same three-color Ramsey input. The stronger four-color Ramsey input from [Tatarevic, Theorem 1.1](https://arxiv.org/pdf/2610.36648v2) gives 59 directly by coloring pairs of the 60 members of a maximal chain by the colors of their differences. We have not replayed that paper's SAT computations.

[Four-color reduction](https://github.com/cyanseek/leaps-in-bounds/blob/156682b33a79af042d132bec4ff1e43f1fa235ff/formal/LeapsInBounds/Proofs/FiniteUnionsFour.lean) · [Search soundness](https://github.com/cyanseek/leaps-in-bounds/blob/156682b33a79af042d132bec4ff1e43f1fa235ff/formal/LeapsInBounds/Proofs/FiniteUnionsReflected.lean) · [Kernel computation](https://github.com/cyanseek/leaps-in-bounds/blob/156682b33a79af042d132bec4ff1e43f1fa235ff/formal/LeapsInBounds/Proofs/FiniteUnionsMasks.lean) · [Merged proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1246) · [Upstream verification](https://github.com/daniel-munro/leaps-in-bounds/blob/c6888c544018c9061efed77ae5ec2edd44f73fce/certificates/verified.yml#L21768)

## 1. Saturation forces reflection

Here is the general mechanism. Suppose $R_{k-1}(3)\le m+1$ and a coloring $c$ on $n=km$ points avoids the required triple. Order the points on each side of any partition $A,B$ independently. Write down the nonempty prefixes on each side, including that entire side when it is nonempty. By the [two-flag inequality](README.md), a given color occurs at most $m$ times across the two lists together.

Indeed, place $A$ at the center of a chain. Before it put $A\setminus X$ for prefixes $X$ of the first order, longest first. After it put $A\cup Y$ for prefixes $Y$ of the other order, shortest first. Give each pair of chain vertices the color of their difference. A monochromatic triangle would give the forbidden triple. The vertices joined to $A$ by any fixed color therefore give a triangle-free coloring in the remaining $k-1$ colors, proving the cap.

The $k$ counts sum to $km$, so **every count equals $m$**. Move the last point of the order on $A$ to the end of the order on $B$. Only two entries change. We lose $A$ and gain $B$ with the point added. Consequently

$$
c(A)=c((A\setminus\{a\})^c)\qquad(a\in A).
$$

Two sets of the same positive size that differ by one exchange have a common predecessor. They therefore have equal colors. Since exchanges connect every layer, the coloring depends only on size. Write $g(x)$ for the common color of the $x$-sets. The identity above now gives

$$
g(x)=g(n+1-x).
$$

Also $g(x)=g(y)=g(x+y)$ is impossible whenever $x,y\ge1$ and $x+y\le n$, by choosing disjoint sets of these sizes. Conversely, any sum-free partition of the sizes gives an avoiding coloring by size. Thus at saturation the only possible obstruction is a reflected Schur coloring.

Reflection is a real restriction. At two colors and $n=4$, the word $2112$ works. At three colors and $n=13$, the word $2332111112332$ works as a reflected Schur coloring, although this is below the three-color saturation threshold. One must rule out the actual reflected coloring in the case at hand.

## 2. The obstruction on 64 sizes

Use the [formal bound $R_3(3)\le17$](https://github.com/daniel-munro/leaps-in-bounds/blob/09a7de130bd54a19e5eb91fc6967d5f35ddcc28c/formal/LeapsInBounds/Proofs/MulticolorRamseyRecurrence.lean). Here $m=16$. We can color $x$ and $65-x$ together, for $1\le x\le32$.

For each color maintain the set $S$ of sizes already assigned to it and a set $F$ of forbidden indices in $1,\ldots,32$. Adding $x$ also adds $y=65-x$. Put $S'=S\cup\{x,y\}$. Add to $F$ the sums and positive differences of $x$ or $y$ with members of $S'$, and half the even member of $\{x,y\}$. Each exclusion follows from one Schur triple. The kernel implementation stores these sets as bit masks.

Choose an unassigned index with the most exclusions, breaking ties in favor of the larger index. Try every color still allowed, keeping just the first unused color because the remaining names are interchangeable. Stop a branch if an index has no choice. A branch reaching depth 32 without a contradiction would prevent the certificate from succeeding.

The soundness argument is deliberately independent of this ordering. A call is incompatible with a putative coloring if the current masks are valid and the call returns true. For the induction step, inspect the actual color of the chosen index. Existing assignments justify all forbidden bits, so that choice is available. If necessary permute the still-unused color names. The extended masks are valid, yielding the contradiction one level down. Thus even an inefficient ordering could not certify a false bound.

## 3. Two implementations

The Lean computation reduces 29 closed subtrees with `decide +kernel`. Twenty further nodes combine their proofs. Each certificate is indexed by all ten parameters of its search state. This lets Lean compare the parameters of a child with those of its parent’s move without evaluating the child subtree twice. All cases and initial parameters are checked by the kernel.

The [Python audit](check_reflection.py) recomputes exclusions using ordinary sets and addition modulo 65. For a reflected class, a difference is a sum with a reflected summand. A modular sum that wraps gives an ordinary sum after reflection of the three terms. The program uses the same branching order so the intermediate states can be compared. It first constructs and checks the two smaller positive examples above.

| Test | Result |
|---|---:|
| Visited states | 72,117 |
| Dead ends | 12,984 |
| Matched certificate statements | 49 of 49 |
| Terminal kernel computations | 29 |
| Reflected four-colorings surviving | 0 |

The audit reads the statements of the subtrees, including the first 32 relevant exclusion bits. The formal proof checks the full masks and the implications between nodes. The Python code is optional.

## 4. Reproduce

Use Python 3.10 or later and a checkout at the commit below. The Lean check uses the checkout’s own toolchain, Lean 4.36.0. Run these commands from this note’s directory. The clone downloads the public repository and Lake obtains the Mathlib cache.

~~~sh
git clone https://github.com/cyanseek/leaps-in-bounds.git bounds-copy
git -C bounds-copy checkout 156682b33a79af042d132bec4ff1e43f1fa235ff
python -B check_reflection.py bounds-copy/formal/LeapsInBounds/Proofs/FiniteUnionsMasks.lean
cd bounds-copy/formal
lake exe cache get
lake build LeapsInBounds.Proofs.FiniteUnionsFour
lake env lean -j1 --run ../scripts/check_lean.lean ../../four-claim.json
~~~

The [checker input](four-claim.json) asks for the original statement with arguments 2, 4 and 64. Its expected output is an empty JSON object. A cold rebuild from the submitted Git sources gave this output. The replay took 61.744 seconds with peak memory of about 9.4 GiB. Changing the last argument to 63, the number of colors to five or the number of sets to three was rejected in each case. Those controls measure what the theorem proves. They make no assertion about whether any of the stronger statements are true.

The argument, Lean code and checks were developed with OpenAI Codex (GPT-6.3 Astra). These measurements are from the contributor side.
