# A Lean proof of simultaneous changes and the finite unions bound

[Mathematical argument](../Many.md) · [Main theorem](FiniteUnionsMany.lean) · [Test cases](Audit.lean) · [Rebuild](replay.py)

For $K$ colors, assume the triangle Ramsey bound $R_{K-1}(3)\le 2d+2$. If $s<2r$ and $s+2r+2\le K$, then

$$
FU_2(K)\le K(2d+1)-s.
$$

The hypothesis on the Ramsey number remains visible in the proof term. The argument allows the number of layers to grow with $K$. It does not enumerate colorings of the ground set.

## Reproduce the result

Use Lean 4.36.0, Git, Python 3.10 or later and the Mathlib release pinned by [the manifest](lake-manifest.json). From this directory, in a fresh checkout with Elan installed, fetch the dependency cache and run the checker.

```sh
lake exe cache get
lake env python3 -I replay.py
```

If this revision of Mathlib and its dependencies are already installed and built in the Lake workspace, the second command suffices. The checker compiles the three supplied upstream files and all fourteen local Lean files in a fresh temporary directory. It uses one Lean thread, treats warnings as errors and disables implicit variable insertion. It checks seven axiom reports and then checks one positive and three negative examples. A clean run ends with

```text
Verified 17 modules, 7 axiom reports, 1 positive and 3 negative elaboration tests.
```

The five main declarations in [Audit.lean](Audit.lean) use only `propext`, `Classical.choice` and `Quot.sound`. The first three examples specialize the theorem as follows.

| Colors | Ramsey input | Conclusion | Status of the input |
|---:|---:|---:|---|
| 5 | $R_4(3)\le66$ | $FU_2(5)\le324$ | Proved by the imported recurrence |
| 5 | $R_4(3)\le60$ | $FU_2(5)\le294$ | Hypothesis in this development |
| 9 | $R_8(3)\le109602$ | $FU_2(9)\le986406$ | Proved by the imported recurrence |

For the last line the comparison with the same Ramsey input is $986410$. Stronger Ramsey estimates can produce better absolute bounds. The three rejection tests set $s=2r$, remove one unit of width, or lower the numerical conclusion by one while keeping the proof unchanged. They test the theorem interface. A rejected application does not disprove a stronger mathematical statement.

## How the proof fits together

1. [FlagParity](FlagParity.lean), [FlagDetector](FlagDetector.lean) and [FlagSum](FlagSum.lean) define cochains over $\mathbb F_2$ on lists. Omitting a rank gives a fixed-point-free pairing. The two-step detector vanishes if either label stays constant.
2. [FlagWord](FlagWord.lean) encodes a flag by a permutation and the insertion times of its cuts. [FlagOrient](FlagOrient.lean) gives the reversing bit. [FlagSplit](FlagSplit.lean) proves uniqueness of the oriented alternating flag. [FlagBuild](FlagBuild.lean) constructs it by sorting signed coordinates. [FlagCount](FlagCount.lean) derives the odd count.
3. [FlagLayer](FlagLayer.lean) reads the first available cut at one end. [FlagChange](FlagChange.lean) forces the cuts in reverse chronological order. The theorem `TwoEnds.Layer.simultaneous` permits any strictly decreasing list of admissible layers. Its labels can differ across layers.
4. [FlagBudget](FlagBudget.lean) gives a shared bound on the counts for two disjoint flags. [FlagMaximum](FlagMaximum.lean) turns a label change into a strict increase of the excess. [FiniteUnionsMany](FiniteUnionsMany.lean) applies this at both ends. The declarations are `TwoEnds.finite_unions_many` and `TwoEnds.finite_unions_by_colors`.

The flag code writes the number of points as $n+2$ and uses zero-based cut indices. Thus `Layer.q` corresponds to $\ell-1$ in the paper. A layer carries one labeling of sets at the two sizes $q+1$ and $q+2$. A pair of functions on the separate sizes is equivalent, since the sizes are distinct. The budget code uses $k+1$ colors. The public theorem uses $K$ for the total.

The independent example `Checks.spaced` uses minimum-element labels at sizes one and three on eight points. The boundary example `Checks.cyclic_failure` verifies that a directed three-cycle defeats the two-end conclusion with one fewer point than required for size one.

## Provenance

The two [statements](LeapsInBounds/Statements/) and the [triangle recurrence](LeapsInBounds/Proofs/MulticolorRamseyRecurrence.lean) come from [Leaps in Bounds at 4516c11](https://github.com/daniel-munro/leaps-in-bounds/tree/4516c11ddaaa4ac84f40adee72e63db46855976d/formal/LeapsInBounds). The checker compares their SHA-256 hashes after line-ending normalization. [FlagBudget](FlagBudget.lean) generalizes the two-flag argument in [the earlier five-color contribution](https://github.com/daniel-munro/leaps-in-bounds/pull/1238). See the [upstream MIT notice](LICENSE-upstream). These notes and proofs were developed with OpenAI Codex.

## 中文核验指南

先读[手稿第二、三节](../Many.md)，再对照[主定理](FiniteUnionsMany.lean)。证明的关键是给每个集合记录各颜色在不同排列中能达到的最大前缀数。某一层的标签一旦改变，这些最大值的总和相对于集合大小就至少多出一个单位。奇偶计数保证同一个排列能在两端同时实现全部指定变化。两端合计至少多出 $2r$ 个单位，而假设只允许 $s$ 个。

[核验文件](Audit.lean)同时覆盖非相邻层和宽度不足的反例。按上面的命令编译即可复核。五色 294 仍以四色 Ramsey 上界 60 为前提。九色数字只用于比较同一递推输入下的节省。
