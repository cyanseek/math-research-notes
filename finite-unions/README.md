# Two-sided flags and a finite unions bound

[Generalization to several units of slack](Many.md). A parity argument with ordered partitions gives a saving linear in the number of colors. The [complete Lean proof](many/) covers the general theorem and the choice of parameters.

For $k$ colors, let $FU_2(k)$ be the least $n$ such that any coloring of the nonempty subsets of an $n$-element set has two disjoint nonempty sets $X,Y$ for which $X,Y,X\cup Y$ have the same color. Write $R_j(3)$ for the $j$-color triangle Ramsey number.

**Theorem.** Suppose $k\ge 5$, $d$ is a nonnegative integer, and $R_{k-1}(3)\le 2d+2$. Then

$$
FU_2(k)\le k(2d+1)-1.
$$

For $k=5$ this gives $10d+4$. The [accepted Lean proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1238) covers this specialization for arbitrary $d$ and uses the repository's proof of $R_4(3)\le66$ to obtain **324**, down from its previous 326. With the separate input $R_4(3)\le60$ from [Tatarevic, Theorem 1.1](https://arxiv.org/pdf/2610.36648v2), the bound is **294**. That input is explicit in the Lean statement for 294. The present note does not reproduce the 287,542 SAT cases in that paper.

The starting point is the elementary comparison $FU_2(k)\le R_k(3)-1$ used in [McKenna's work on three colors](https://aixiv.online/pdf/2612.06630). Coloring intervals of a single linear order and applying the standard Ramsey recurrence gives $k(2d+1)+1$ under the same hypothesis. We gain two elements by letting the orders on opposite sides of a cut vary independently.

## 1. Two independent flags

Suppose a coloring $c$ avoids the required triple. A flag on $A$ is the list of all nonempty prefixes of a permutation of $A$. Let $h_i(P)$ count prefixes of color $i$ on flag $P$ and put

$$
M_i(A)=\max_{P\text{ on }A} h_i(P),\qquad
e(A)=\sum_i M_i(A)-|A|.
$$

Call $A$ flat if every flag on $A$ has the same histogram. This is equivalent to $e(A)=0$, since every histogram has sum $|A|$ and lies below the coordinatewise maximum.

For disjoint $A,B$ and every $i$ we have

$$
M_i(A)+M_i(B)\le 2d+1. \tag{1}
$$

Indeed, choose a maximizing flag on each side for just this $i$. Form a chain by listing $A\setminus X$ for the prefixes $X$ of the first flag in reverse order, followed by $A$, followed by $A\cup Y$ for the prefixes $Y$ of the second flag in forward order. Color pairs of chain vertices by the color of their set difference. A monochromatic triangle would produce two nonempty disjoint successive differences and their union, a contradiction. The vertices joined to $A$ by color $i$ therefore induce a complete graph using only the other $k-1$ colors, with no monochromatic triangle. This proves (1).

One should not assume that a single flag realizes all the maxima. Inequality (1) uses a fresh pair of flags for each color.

## 2. A label on at least one side

Take $n=k(2d+1)-1$. Put $t=\lfloor n/2\rfloor=kd+\lfloor(k-1)/2\rfloor$. Fix any $2t$ points as the ground set for the exchange argument. When $k$ is even, one point remains outside it. In this section and the exchange argument the superscript $c$ denotes complement **within those $2t$ points**.

For each bisection $A,A^c$, append the outside point, if any, to $A^c$ to get $B$. Summing (1) for $A,B$ gives $e(A)+e(B)\le 1$. Also $e(A^c)\le e(B)$, because appending the same final set to a pair of flags preserves the difference of their histograms. More explicitly, a flag maximizing a single color on $A^c$ extends to one on $B$, with an extra occurrence of the color of $B$ when the point is present. Thus $\sum_i M_i$ increases by at least as much as the cardinality. At least one of $A,A^c$ is flat.

For a flat $t$-set $A$, every flag on any $(t-1)$-subset of $A$ has the same histogram, since appending $A$ adds the same last color. As $t-1>kd$, at least one color appears at least $d+1$ times in that histogram. Label $A$ by the least such color in $\{1,\ldots,k\}$. Give nonflat sets label zero.

The labeling $L$ has the following properties.

1. For every $A$, at least one of $L(A),L(A^c)$ is nonzero.
2. Two nonzero labels agree if their $t$-sets differ by one exchange. The sets have a common $(t-1)$-subset.
3. Two nonzero labels differ if the sets meet in at most one point. Choose a $(t-1)$-subset of the first avoiding the second, and any $(t-1)$-subset of the second. A common label would give at least $2d+2$ occurrences, contradicting (1).

The requirement $k\ge5$ matters here. For three colors the strict inequality $t-1>kd$ fails.

## 3. An exchange obstruction

The following argument works for any ordered label set with a least element 0. Join two $t$-subsets of a $2t$-set by an edge when one exchange takes one to the other. This is the Johnson graph. Write

$$
v(A)=\max\{L(A),L(A^c)\},\qquad s(A)=\mathbf 1_{\{L(A)>L(A^c)\}}.
$$

The maximum is positive and unique by properties 1 and 3. It is invariant under complementation, while the winning side $s$ flips.

For neighbors $A,B$ the winning sides are equal exactly when the winning values are equal. In fact, winners on the same side agree by property 2 applied to $A,B$ or to their complements. Winners on opposite sides differ by property 3, since $A$ meets $B^c$ in just one point and conversely.

Give a directed edge $A\to B$ the increment $w(A,B)=\operatorname{sgn}(v(B)-v(A))$. Around a triangle two of the three bits agree, hence two of the three values agree. The increments therefore sum to zero.

**Integration on the layer.** An antisymmetric integer increment summing to zero on triangles is a difference $f(B)-f(A)$ on a Johnson graph of any ground-set size. To see this, induct on that size for fixed $t$. The layer on $t$ elements has one vertex. When a new element $x$ is added, each new vertex containing $x$ has old neighbors formed by replacing $x$ by a missing old element. These neighbors form a clique. Extend the potential from any one of them, with independence of choice following from the triangle condition. Two adjacent new vertices have a common old neighbor, the union of their traces after deleting $x$. Another triangle checks their edge. The same induction shows connectivity.

Now $w(A^c,B^c)=w(A,B)$, so $f(A)-f(A^c)$ is constant. Complementing reverses the sign of this constant, so it is zero. But the parity of the increment records exactly whether the winning bit changes. Thus $f(A)-s(A)$ has constant parity. Complementation fixes $f$ and flips $s$, a contradiction. This finishes the proof.

## 4. What the numbers mean

| Input used | Direct Ramsey recurrence and one flag | Two-sided flags |
|---|---:|---:|
| $R_4(3)\le66$ | 326 | 324 |
| $R_4(3)\le60$ | 296 | 294 |

For the first column of numerical bounds, in a triangle-free coloring of a complete graph with $k$ colors, the neighbors of each vertex in each color have size at most $2d+1$. Hence the order is at most $k(2d+1)+1$. On $n$ elements a chain starting with the empty set has $n+1$ vertices. The two-sided argument rules out an avoiding subset coloring even when its chain need only have $k(2d+1)$ vertices. It does not improve the ordinary graph Ramsey number.

As a scope check, $k=7$ gives $FU_2(7)\le14d+6$ given $R_6(3)\le2d+2$. With $k=3$ and $R_2(3)=6$, plugging $d=2$ into the same expression would give 14, which agrees with [McKenna's theorem](https://doi.org/10.5281/zenodo.25371007). Our proof cannot give that conclusion. A predecessor could have histogram $(2,2,2)$, with no forced heavy color. For $k=6$ the ground set in Section 2 has $12d+4$ points and the outside point yields the bound $12d+5$. The same deletion would give $t-1=kd$ at $k=4$, so the heavy-label argument stops there. A [different argument at saturation](Four.md) treats four colors.

## Proof files

* [Exchange obstruction](https://github.com/daniel-munro/leaps-in-bounds/blob/5abef5fb2d234f10d48011d6d2976b51793a0222/formal/LeapsInBounds/Proofs/FiniteUnionsExchange.lean). The lemma uses an arbitrary finite ground set.
* [Two-sided flags for five colors](https://github.com/daniel-munro/leaps-in-bounds/blob/5abef5fb2d234f10d48011d6d2976b51793a0222/formal/LeapsInBounds/Proofs/FiniteUnionsTwoChains.lean). The statements near the end separate the general reduction, the closed theorem at 324 and the implication at 294.
* [Official verification](https://github.com/daniel-munro/leaps-in-bounds/actions/runs/53098015104) · [record on the upstream branch](https://github.com/daniel-munro/leaps-in-bounds/blob/f6b438ddb4016bbb976df07ce42c71a8e70aab14/certificates/verified.yml#L21780)

To reproduce from a checkout of [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/tree/f6b438ddb4016bbb976df07ce42c71a8e70aab14), use its pinned Lean 4.36.0 environment.

~~~sh
cd formal
lake exe cache get
lake build LeapsInBounds.Proofs.FiniteUnionsTwoChains
~~~

The original replay checked the repository's exact upper-bound statement with arguments 2, 5 and 324. Lean reported only propositional extensionality, classical choice and quotient soundness. The extension to all $k\ge5$ in this note is a written proof.

The argument and formalization were developed using OpenAI Codex (GPT-6.3 Astra). The upstream verification is automated.
