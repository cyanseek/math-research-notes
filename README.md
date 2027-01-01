# Mathematical notes and proof files

[中文导读　OpenAI 最新四组数学手稿](december-2026/) · [39 pairs of Lean declarations](december-2026/links.md) · [Two-sided flags and a finite unions bound](finite-unions/)

## Four problems

Each link leads to a statement, an argument and the scope of the checks. An accepted certificate is identified separately from a numerical improvement over a particular benchmark.

| Problem | Result | Evidence |
|---|---|---|
| [Finite unions](finite-unions/) | $FU_2(5)\le324$. Assuming $R_4(3)\le60$ gives 294. | [The 324 proof was merged](https://github.com/daniel-munro/leaps-in-bounds/pull/1238). The 294 specialization takes the Ramsey inequality as a hypothesis. |
| [Stepwise transmission irregular graphs](https://github.com/cyanseek/stepwise-irregular-girth/tree/main/horizon) | A girth-eight graph on 105 vertices, down from the 399-vertex benchmark. | [Lean witness](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/Graph105.lean), [sharpness under symmetry and degree conditions](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/BIREGULAR.md), [benchmark submission](https://github.com/ewang26/HorizonMath/issues/23). |
| [Signed autoconvolution](https://github.com/cyanseek/signed-autoconvolution) | A smaller exact upper witness. A short independent lower proof of $68/59$. A stronger candidate conditional on a published computation. | [Upper replay](https://github.com/cyanseek/signed-autoconvolution/tree/main/lean), [accepted lower proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1241), [one-frequency transfer](https://github.com/cyanseek/signed-autoconvolution/tree/main/transfer). |
| [Abelian squares on a circle](https://github.com/cyanseek/circular-abelian-squares) | Sharp growth under odd dilations. Two sufficient conditions for the odd-length endpoint. | [Lean and direct factor counts](https://github.com/cyanseek/circular-abelian-squares/blob/main/SparseGaps.md). The unrestricted endpoint is open. |

## 中文阅读顺序

想看方法，先读[四组手稿分析](december-2026/)。想核陈述，可直接打开[目标和实现对照表](december-2026/links.md)。想看这些方法如何用在较小的问题上，可以从[有限并数证明](finite-unions/)入手。两边分别计数，只差一个空位，就能把大规模的染色问题变成交换一个元素时的奇偶矛盾。

The research notes and code were prepared using OpenAI Codex. They are independent contributions. References identify the underlying publications, data and formal statements.
