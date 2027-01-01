# Mathematical notes and proof files

[中文导读　OpenAI 新发的四组数学手稿](december-2026/) · [39 pairs of Lean declarations](december-2026/links.md)

## Results and scope

| Problem | What changed | Proofs and checks |
|---|---|---|
| [Finite unions, four colors](finite-unions/Four.md) | [A restricted Schur problem](finite-unions/OneSpare.md) has exact threshold 62, giving $FU_2(4)\le63$ by two exhaustive checks and a [Lean proof of 63](https://github.com/daniel-munro/leaps-in-bounds/pull/1250). The previous proof gave 64, down from 65 in that repository. | [Merged 64 certificate](https://github.com/daniel-munro/leaps-in-bounds/pull/1246) and [independent set computation](finite-unions/check_reflection.py). |
| [Finite unions, five and more colors](finite-unions/) | $FU_2(5)\le324$, down from 326. A separate implication gives 294 assuming $R_4(3)\le60$. | [Merged 324 proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1238). [Simultaneous changes](finite-unions/Many.md) give a saving linear in the number of colors against the same Ramsey recurrence. |
| [Transmission irregular graphs of girth at least eight](https://github.com/cyanseek/stepwise-irregular-girth/tree/main/horizon) | [At least 61 vertices](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/ORDERS_57_59.md) and [at most 105](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/Graph105.lean), improving on a 399-vertex reference. | The example has a Lean proof. The lower bound combines a [minimum-degree theorem at all orders](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/MINIMUM_DEGREE.md) and finite checks. [105 is sharp if one part is transitive](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/ONE_PART.md), using additional finite computations. [HorizonMath submission](https://github.com/ewang26/HorizonMath/issues/23). |
| [Signed autoconvolution](https://github.com/cyanseek/signed-autoconvolution) | A smaller exact upper witness and a single-file lower proof improving $68/59$ to $111/92$. Both short lower bounds remain below Tomar’s $4/3$. | [Upper replay](https://github.com/cyanseek/signed-autoconvolution/tree/main/lean), [merged contour proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1241), [harmonic test](https://github.com/cyanseek/signed-autoconvolution/blob/main/lean/HARMONICS.md) and its [merged Lean proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1244). A [stronger conditional candidate](https://github.com/cyanseek/signed-autoconvolution/tree/main/transfer) separately relies on a large external computation. |
| [Abelian squares on a circle](https://github.com/cyanseek/circular-abelian-squares) | [The odd-length endpoint through eleven occurrences](https://github.com/cyanseek/circular-abelian-squares/blob/main/Eleven.md) extends Schubr’s range of seven. This uses Lean reductions and 37 external solver decisions. [Exact counts under two odd multipliers](https://github.com/cyanseek/circular-abelian-squares/blob/main/OddScaling.md) and [invariance under admissible coprime strides](https://github.com/cyanseek/circular-abelian-squares/blob/main/CoprimeStride.md) give additional families. | Lean proofs and direct counts cover [sparse and locally balanced gaps](https://github.com/cyanseek/circular-abelian-squares/blob/main/SparseGaps.md) and [families with isolated letters](https://github.com/cyanseek/circular-abelian-squares/blob/main/IsolatedLetters.md). The general endpoint remains open here. |

## 中文阅读顺序

想看方法，先读[四组手稿分析](december-2026/)。想核对形式化的范围，可以逐项打开[目标和实现对照表](december-2026/links.md)。这几项独立研究共用一个问题。现有估计在哪种情况下必须取等，哪一步还留有余量？

[四色有限并数](finite-unions/Four.md)正好取等。把一个点挪到另一边，颜色计数仍须完全相同，染色因此只能取决于集合大小。少一个点时，能保证至少一侧的计数固定，但由此可以[筛出较小的和式](finite-unions/OneSpare.md)。四色染色中，总能找到 $x\le y$ 的同色和式 $x+y=z$。要求 $2x+y\le62$ 已经足够，改成 61 就有反例。[63 的 Lean 证明](https://github.com/daniel-munro/leaps-in-bounds/pull/1250)将搜索分成了 345 段，每段都由内核核对。另据 [Tatarevic 的论文](https://arxiv.org/pdf/2610.36648v2)，采用该文的四色 Ramsey 上界 60，直接用区间法可得更强的 59。这里的 63 与 64 只借用三色 Ramsey 上界 17。

[五色问题](finite-unions/)中，两边合计允许有一个空位。仍能保证有一边的计数完全固定，再利用互换两点的奇偶性得到矛盾。进一步，[同时改变多个相邻层的标签](finite-unions/Many.md)能处理多个空位。沿用相同的 Ramsey 输入，相比直接递推，8 色省 3 个点，9 到 11 色省 4 个点。

[图论结果](https://github.com/cyanseek/stepwise-irregular-girth/tree/main/horizon)把构造与最优性分开。105 个点的例子有 Lean 证明。只要一侧具有传递对称性，就能证明它最小。去掉对称性和正则性之后，[下界提至 61](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/ORDERS_57_59.md)。还可以证明，只要含圈且围长至少为六，每个顶点至少有三个邻点。

[自卷积的谐波证明](https://github.com/cyanseek/signed-autoconvolution/blob/main/lean/HARMONICS.md)把不同频率的误差写成对同一个非负函数的积分，再合起来估计。它不依赖大型外部证书。[环形词的换步证明](https://github.com/cyanseek/circular-abelian-squares/blob/main/CoprimeStride.md)则只保留类型总数，固定长度的计数可以改变。接着，把具有相同字母计数的类型连起来，检查能否把图分成不相连的两部分。这样就能将[奇长环形词中一种字母至多出现 7 次的结论推到 11 次](https://github.com/cyanseek/circular-abelian-squares/blob/main/Eleven.md)，另一种字母的次数不限。11 次时已经有断开的例子，这时改数重复的列。前 30 个判定由两套求解器分别复核，新增的 7 个用 Z3 核验。

The notes and code were developed with OpenAI Codex. These are independent contributions. The linked papers, benchmarks and repositories identify their authors, statements and datasets.
