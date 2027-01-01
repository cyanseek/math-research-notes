# Simultaneous changes of labels on two disjoint chains

[Complete Lean formalization](many/) · [Main declaration](many/FiniteUnionsMany.lean) · [Rebuild instructions and checks](many/README.md#reproduce-the-result)

## 1. A bound for finite unions

Let $FU_2(k)$ be the least size of a ground set for which every $k$-coloring of the nonempty subsets has disjoint nonempty sets $X,Y$ with $X,Y,X\cup Y$ of one color. Let $R_j(3)$ be the $j$-color triangle Ramsey number.

**Theorem.** Suppose $R_{k-1}(3)\le 2d+2$. For integers $r\ge1$ and $s\ge0$ with

$$
s<2r,\qquad k\ge s+2r+2,
$$

we have

$$
\boxed{FU_2(k)\le k(2d+1)-s.}
$$

The comparison is with the recurrence bound $k(2d+1)+1$ from a single ordering, **using the same Ramsey input**. The saving grows linearly with $k$. This is a bound in terms of the input. It need not beat a calculation with a different input or a direct bound on $R_k(3)$.

| Number of colors | $r$ | $s$ | Saving from the recurrence |
|---|---:|---:|---:|
| 5–7 | 1 | 1 | 2 |
| 8 | 2 | 2 | 3 |
| 9–11 | 2 | 3 | 4 |
| 12 | 3 | 4 | 5 |
| 13–15 | 3 | 5 | 6 |

In general take $r=\lfloor k/4\rfloor$ and $s=\min(2r-1,k-2r-2)$ for $k\ge5$. The [one-unit proof](README.md) only needs one middle layer on each side. The issue here is how to force changes on **consecutive** layers, when simply exchanging elements at all the relevant positions would use some elements twice.

The proof below is finite. It uses two observations.

1. A color can be chosen either from a set of size $\ell$ or from its one-point extension **before** the last contribution is added. Disagreement forces an increase in a monotone integer.
2. There is a permutation where these two choices disagree at every prescribed layer, both from the left and from the right. The proof counts ways of inserting cuts into a permutation modulo reversal.

## 2. Counting the cost of a change

Assume an avoiding coloring $c$ on $n=k(2d+1)-s$ elements. For each set $A$, let $M_i(A)$ be the maximum number of prefixes of color $i$ among all orderings of $A$. Count nonempty prefixes only. Put

$$
e(A)=\sum_i M_i(A)-|A|\ge0.
$$

For disjoint $A,B$ the [two-flag inequality](README.md#1-two-independent-flags) gives $M_i(A)+M_i(B)\le2d+1$. To see this, use a maximizing order on each side for that particular $i$. Place the sets obtained by deleting prefixes from $A$ in increasing order, followed by $A$, then the sets obtained by adding prefixes of $B$. Color pairs of chain vertices by the color of the difference. No triangle is monochromatic. The neighbors of $A$ in color $i$ therefore use only $k-1$ colors among themselves and have total size at most $2d+1$. In particular,

$$
e(A)+e(A^c)\le s. \tag{1}
$$

For a nonempty $B$ define the counts before the last step by

$$
P_i(B)=M_i(B)-\mathbf1_{\{c(B)=i\}}.
$$

If $A\subset B$ and $|B|=|A|+1$, appending the last element gives $M_i(A)\le P_i(B)$ for every $i$. Summing gives $e(A)\le e(B)$. Equality forces $M_i(A)=P_i(B)$ **in every coordinate**.

For $\ell=kd+1,\ldots,kd+r$ give each $\ell$-set $A$ the label $f_\ell(A)=\min\{i:M_i(A)>d\}$ and each $(\ell+1)$-set $B$ the label $g_\ell(B)=\min\{i:P_i(B)>d\}$. Both labels exist since each vector has sum at least $\ell>kd$. Disjoint sets have distinct labels, including a comparison between $f_\ell$ and $g_\ell$, by the two-flag inequality. Thus

$$
f_\ell(A)\ne g_\ell(B)\ \Longrightarrow\ e(B)\ge e(A)+1
\qquad(A\subset B). \tag{2}
$$

The next lemma gives an ordering with all $r$ changes on the left and all $r$ changes on the right. Its size hypothesis follows from $n\ge 2(kd+r+1)$. The two disjoint end sets of size $kd+r+1$ then have excess at least $r$ each. Enlarge one to the complement of the other. Monotonicity and (1) give $2r\le s$, the desired contradiction.

## 3. A simultaneous-change lemma

Let $J$ be a set of $r$ distinct positive integers with $n\ge2(\max J+1)$. At each $\ell\in J$ label the $\ell$-sets by $f_\ell$ and the $(\ell+1)$-sets by $g_\ell$. Assume that within this pair of layers any two disjoint sets receive different labels. The labels for different values of $\ell$ need not be related.

**Lemma.** There is a permutation of the $n$ elements such that, writing $L_a,R_a$ for its first and last $a$ elements as sets,

$$
f_\ell(L_\ell)\ne g_\ell(L_{\ell+1}),\qquad
f_\ell(R_\ell)\ne g_\ell(R_{\ell+1})
\quad\text{for every }\ell\in J.
$$

The proof uses a parity count. Here are all of its ingredients.

### Flags and reversal

A face is an ordered partition into at least two nonempty blocks. A refinement inserts cuts, preserving the order of the blocks. A maximal flag starts with two blocks and splits one block at each step until all blocks are singletons. Equivalently choose a permutation of the $n$ elements and an order for inserting the $n-1$ cuts between successive elements. Record the partition after each cut. There are $N+1$ faces in the flag, where $N=n-2$. Reversal $\tau$ reverses the block order in every face. It has no fixed face, so it pairs flags.

**Boundary cancellation.** If we omit any one face of a maximal flag there are exactly two ways of restoring it. To omit a face other than the last is to forget the order of two consecutive cut insertions. To omit the last is to forget the order within the sole remaining two-element block. The two completions belong to different reversal pairs, since the other faces are fixed in the completion step.

Work modulo two. The letters $s,d$ in the parity calculation below are local to this section and independent of the numerical parameters in Section 1. A cochain of degree $p$ assigns a bit to each chain of $p+1$ faces. Its coboundary $\delta a$ sums its values after omitting each face in turn. The product $ab$ evaluates $a$ on the first $p+1$ faces and $b$ on the rest starting at the last face of that first piece. Thus the pieces share one face. We have

$$
\delta^2 a=0,\qquad \delta(ab)=(\delta a)b+a(\delta b).
$$

In the first identity each pair of omissions appears twice. In the second the two extra terms at the join cancel. A cochain is closed if its coboundary vanishes. For an invariant cochain of degree $N$ sum one value per reversal pair of maximal flags. By boundary cancellation this sum vanishes on $\delta a$ for every invariant $a$ of degree $N-1$. In particular replacing one closed invariant factor by itself plus the coboundary of an invariant cochain does not change the sum of a product of closed invariant factors of total degree $N$.

### An odd count

Number the elements $0,\ldots,n-1$. For a face $v$ let $j(v)$ be the least element outside the block of 0, and $s(v)$ the bit indicating that this element is to the right of 0. Then $s(\tau v)=1+s(v)$, so $d=\delta s$ is invariant and closed.

The sum of $d^N$ over reversal pairs is one. A contributing flag must alternate the bit at every step. The number $j(v)$ cannot increase under refinement. When it stays the same its side also stays the same. It must therefore decrease strictly through $n-1,n-2,\ldots,1$. This means successively splitting off the singletons $n-1,n-2,\ldots,1$ from the block containing 0. There are just two ways to alternate their sides, and they are reversals of each other.

### Detecting a change at both ends

At every face $v$ let $(a(v),b(v))$ be any two distinct labels interchanged by reversal. Assign the labels an arbitrary total order. Put $u(v)=[a(v)>b(v)]$ and $h=\delta u$. The cochain $h$ can replace $d$ in the preceding count since $u+s$ is invariant. We can replace $d^2$ by an invariant closed cochain $B$ of degree two that vanishes on any triangle where either the first or the second label is constant.

Here is the formula. On an edge $v,w$ put $p(v,w)=0$ if neither label agrees or both agree. If just one agrees, set

$$
p(v,w)=(u(v)+t)h(v,w),\qquad
t=\begin{cases}0& a(v)=a(w),\\1& b(v)=b(w).\end{cases}
$$

The bit $t$ flips under reversal when it is used, so $p$ is invariant. Take $B=h^2+\delta p$. To check the vanishing, suppose one label is constant on the triangle. Then the same $t$ can be used on each edge, including any edge where both labels agree since $h=0$ there. Thus $\delta p=h^2$ on this triangle by direct expansion. This is the required cancellation.

### Forcing the cuts in order

For each $\ell\in J$, use the following left label on each ordered partition.

* If there is a cut immediately after position $\ell$, take $f_\ell(L_\ell)$.
* Otherwise if there is a cut after position $\ell+1$, take $g_\ell(L_{\ell+1})$.
* Otherwise take a dummy label distinguished from all actual labels, indexed by the bit $s(v)$.

Use the same rule from the right, with the dummy indexed by $1+s(v)$. Both actual sets, if used, are determined by whole blocks. They are disjoint by the size hypothesis, so their labels are different. Two dummies are also distinct. The resulting pair is interchanged by reversal. Let $B_\ell$ be the corresponding cochain $B$.

List $J$ in **decreasing** order as $\ell_1,\ldots,\ell_r$. The sum of

$$
d^{N-2r}B_{\ell_1}\cdots B_{\ell_r}
$$

over reversal pairs is still one. The exponent is nonnegative since $\max J\ge r$. Take any contributing flag. Its last $2r$ refinements come in consecutive pairs, one triangle for each factor $B_{\ell_j}$. At the start of that triangle neither cut at distance $\ell_j$ from an end can be present. Otherwise that end's label stays fixed and the factor vanishes.

In fact the two cuts inserted in each pair are exactly these two prescribed cuts. At the start of pair $j$ there are $2(r-j+1)$ missing cuts. The cuts prescribed by **all** pairs from $j$ onward must still be absent, and these are distinct and exhaust the missing positions. This proves the assertion. In particular, the cuts at distance $\ell_j+1$ from the ends are already present at the start of pair $j$. This is where decreasing order matters.

The left label therefore starts at $g_{\ell_j}(L_{\ell_j+1})$ and ends at $f_{\ell_j}(L_{\ell_j})$, and only these two labels can occur. A nonzero factor forces them to differ. It does the same on the right. The final permutation of the flag proves the lemma. $\square$

## 4. Checks and the width condition

One point less can fail in the simultaneous-change lemma. Use three points, $\ell=1$, each singleton labeled by its point. On a pair use its winner in the cyclic tournament. Disjoint sets have different labels, yet changes at both ends would require the middle point of a permutation to beat both others. There is no such point.

Run `python -B audit_changes.py` with Python 3.10 or later. The [script](audit_changes.py) evaluates the cochains on explicit ordered partitions. It also enumerates the successful permutations directly without using the cochains. Counts in the last four columns are modulo reversal in the sense of counting one representative of each pair, before reducing any count modulo two.

| $n$ | Selected layers | Labels | Flag pairs | Initial products equal to 1 | Modified products equal to 1 | Permutation pairs satisfying all changes |
|---:|---|---|---:|---:|---:|---:|
| 4 | 1 | least member | 72 | 1 | 3 | 3 |
| 6 | 2, 1 | least member | 43,200 | 1 | 9 | 10 |
| 6 | 2, 1 | reversed order with a common last class | 43,200 | 1 | 9 | 9 |

In the last test the labels are $\min(7-2\ell,\min_{i\in A}(5-i))$ on the ground set $\{0,\ldots,5\}$. The common last class is intersecting because it is supported on only $2\ell-1$ elements.

The tests also cover 1,728 ordered triples and 20,736 ordered quadruples of distinct-endpoint pairs from four labels, 80 histogram extensions, the cyclic obstruction above and the invalid constant labeling. These finite checks exercise the argument. The proof for arbitrary parameters is in Sections 2–3. The [Lean proof](many/FiniteUnionsMany.lean) covers the full parameter range. [Additional checks](many/Audit.lean) use nonconsecutive layers on eight points and prove the three-point obstruction directly.

The argument and checks were developed with OpenAI Codex (GPT-6.3 Astra).
