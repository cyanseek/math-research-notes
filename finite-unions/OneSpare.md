# One unit of slack and a restricted Schur problem

Color the positive integers $1,\dots,D-1$ with four colors. A forbidden triple has the form

$$
x,\ y,\ x+y,\qquad 1\le x\le y,\qquad 2x+y\le D
$$

and has just one color. The summands may be equal.

**Theorem 1.** The least $D$ for which every four-coloring contains such a triple is **62**.

**Corollary.** The two-set finite unions number satisfies $FU_2(4)\le63$.

The corollary uses only the classical bound $R_3(3)\le17$ as a Ramsey input. It improves the [64-point argument](Four.md) under this restriction. The numerical result is weaker than $FU_2(4)\le59$ obtained by applying [Tatarevic's four-color result](https://arxiv.org/pdf/2610.36648v2) to a single chain. The point of the reduction is to handle a missing unit of capacity, where the symmetry of the 64-point proof can fail. We give an exact threshold for the resulting arithmetic problem. We do not claim an exact value for the finite unions number.

## A reduction for any number of colors

Suppose $R_{k-1}(3)\le m+1$, $n=km-1$, and the nonempty subsets of an $n$-element set have a $k$-coloring $c$ with no disjoint nonempty $X,Y$ such that $X,Y,X\cup Y$ all have the same color. We will produce a $k$-coloring avoiding the triples above at $D=n-1$.

A flag on $A$ lists the nonempty prefixes of an ordering of $A$. Call $A$ flat if all its flags have the same color counts.

1. **Every partition has a flat side.** For each color, maximize its number of appearances on a flag of $A$ and add its independent maximum on a flag of $A^c$. The [two-flag inequality](README.md#1-two-independent-flags) says that each such sum is at most $m$. On a nonflat side the sum of the maxima is at least the size of that side plus one. Two nonflat sides would therefore require at least $n+2$ slots, but only $km=n+1$ are available.
2. **Every subset of a flat set is flat.** Append the remaining elements in a fixed order to any two flags of the subset. The added colors are identical. Moreover, on a flat set the color depends only on size. Swapping two successive elements in a flag changes only one prefix, so the color of that prefix must stay fixed. Any two sets of equal size can be related by such exchanges.
3. **A short initial range is always uniform.** If the whole set is flat, use any flag. Otherwise take a smallest nonflat set $B$ and put $b=|B|\ge2$. Every two sets of size $t\le b-2$ differing by one exchange have a union of size $t+1<b$. That union is flat. By a sequence of exchanges, the color is constant on the entire layer of size $t$.
4. **Choose one flag.** Order $A=B^c$ first and then $B$, and write $P_j$ for the prefix of size $j$. Let $g(j)=c(P_j)$. Take $1\le x\le y$ with $2x+y\le n-1$. If $x\le b-2$, the difference $P_{x+y}\setminus P_y$ has color $g(x)$ by Step 3. If $x\ge b-1$, then $x+y\le n-b$, so the difference and $P_x$ lie in the flat set $A$ and again have the same color. In either case a monochromatic triple for $g$ would give the forbidden disjoint pair $P_{x+y}\setminus P_y,P_y$ for $c$. The same argument applies immediately if the entire set is flat.

For $k=4$ and $m=16$, this requires a coloring at $D=62$. Theorem 1 rules it out. Notice why the smaller summand occurs twice in the restriction. Either it lies in the globally uniform layers, or its size forces the whole sum inside the flat part of the flag.

## The finite check

For $D=61$ this word works, read from left to right starting at index one.

~~~text
122134422133323144221412244134233133243141221412243121341212
~~~

Here is a direct check in Python.

~~~python
w = "122134422133323144221412244134233133243141221412243121341212"
assert len(w) == 60 and set(w) <= set("1234")
assert all(not (w[x-1] == w[y-1] == w[x+y-1])
           for x in range(1, 61) for y in range(x, 62 - 2*x))
~~~

Every smaller instance follows by restriction. This word need not come from a subset coloring. The [short Lean check](Sharp.lean) proves that the word works at 61. It also checks a failure at 62, namely $x=2$, $y=58$, $x+y=60$. With Lean 4.36.0, run `lean Sharp.lean` from this directory. Only the standard library is needed.

For $D=62$ we use two independent traversals.

* [Increasing order](weighted.cpp). When assigning $y$ to a class, mark $x+y$ as forbidden in that class for each member $x\le (D-y)/2$ already in the class, including $y$ itself. The program does this with a bit shift. A branch dies if any later index is forbidden in every color.
* [Hypergraph order](hypergraph.cpp). List the triples first. For each pair of same-color indices, forbid its completions. The triple $x,x,2x$ requires only a single assignment at either endpoint to forbid the other. Visit an index with three forbidden colors first if possible, then one with two, otherwise the smallest unassigned index. Drop any node with an impossible index.

Each program tries every allowed color, taking just one unused color when several are available. Permuting unused colors preserves every constraint and every decision already made. Only consequences of explicit triples can delete a choice. Thus a valid coloring would leave a path to a full assignment in either traversal. The programs use unsigned 64-bit masks and bit $j$ for index $j$. All generated indices are at most $D-1=61$ for the larger instance.

| Traversal | Calls at 61, first witness | Calls at 62, exhausted |
|---|---:|---:|
| Increasing order | 11,784,617 | 20,935,333 |
| Hypergraph order | 240,290 | 518,548 |

Both programs check their own witness directly and fail if either existence result differs from the table. They find different valid words at 61. At 62 both finish without a witness.

~~~sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic weighted.cpp -o weighted
./weighted
g++ -std=c++20 -O3 -Wall -Wextra -pedantic hypergraph.cpp -o hypergraph
./hypergraph
~~~

## Lean proof and replay

The [63-point submission](https://github.com/daniel-munro/leaps-in-bounds/pull/1250) checks both Theorem 1 at 62 and the finite unions corollary. The C++ binaries above are not inputs to the proof.

* [FiniteUnionsSlack](https://github.com/cyanseek/leaps-in-bounds/blob/88d1af3c36f3e9339095e2856d1747ea9b57198e/formal/LeapsInBounds/Proofs/FiniteUnionsSlack.lean) orders a **largest** flat set $A$ first. This works for the same reason as ordering the complement of a smallest nonflat set first. If the union of two $x$-sets differing by one exchange were nonflat, its complement would be a flat set of size $63-x-1$. When $2x+y\le62$ and $x+y>|A|$, that size is larger than $|A|$. Hence all the exchanges preserve color.
* [WeightedSchur](https://github.com/cyanseek/leaps-in-bounds/blob/88d1af3c36f3e9339095e2856d1747ea9b57198e/formal/LeapsInBounds/Proofs/WeightedSchur.lean) proves that the search only removes impossible colors, and justifies choosing a single representative for the colors not yet used.
* [WeightedSchurMasks](https://github.com/cyanseek/leaps-in-bounds/blob/88d1af3c36f3e9339095e2856d1747ea9b57198e/formal/LeapsInBounds/Proofs/WeightedSchurMasks.lean) divides the search into 345 terminal kernel computations and 220 joins. The [optional audit](audit_headers.py) reconstructs the 630 constraints with literal sets. On a full traversal it matched all 565 statements, visited 518,548 nodes, counted 99,926 dead ends and rejected four mutations of the initial data.

Run in this directory with Python 3.10 or later, Git, and Lean managed by elan. The checkout pins Lean 4.36.0.

~~~sh
git clone https://github.com/cyanseek/leaps-in-bounds.git spare-copy
git -C spare-copy checkout 88d1af3c36f3e9339095e2856d1747ea9b57198e
python -B audit_headers.py spare-copy/formal/LeapsInBounds/Proofs/WeightedSchurMasks.lean
cd spare-copy/formal
lake exe cache get
lake build LeapsInBounds.Proofs.FiniteUnionsSlack
lake env lean -j1 --run ../scripts/check_lean.lean ../../spare-claim.json
~~~

The [checker input](spare-claim.json) asks for the original finite unions predicate with arguments 2, 4 and 63. On a fresh build, the repository checker returned `{}` in 485.025 seconds at about 9.34 GiB peak RSS. These measurements are from the contributor side. A second run rejected all three modified claims (62 points, five colors, or three sets). Those controls test the theorem type only.

The argument, code and checks were developed using OpenAI Codex (GPT-6.3 Astra).
