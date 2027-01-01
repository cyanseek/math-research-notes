# Mathematical notes and proof files

[中文导读　OpenAI 新发的四组数学手稿](december-2026/) · [39 pairs of Lean declarations](december-2026/links.md)

## Results and scope

| Problem | What changed | Proofs and checks |
|---|---|---|
| [Finite unions, four colors](finite-unions/Four.md) | $FU_2(4)\le64$, down from 65. The lower bound is 45. | [Lean certificate](https://github.com/daniel-munro/leaps-in-bounds/pull/1246) and [independent set computation](finite-unions/check_reflection.py). |
| [Finite unions, five and more colors](finite-unions/) | $FU_2(5)\le324$, down from 326. A separate implication gives 294 assuming $R_4(3)\le60$. | [Merged 324 proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1238). The note gives the general two-flag bound for all $k\ge5$. |
| [Transmission irregular graphs of girth at least eight](https://github.com/cyanseek/stepwise-irregular-girth/tree/main/horizon) | [At least 37 vertices](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/SEPARATION.md) and [at most 105](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/Graph105.lean), improving on a 399-vertex reference. | The example has a Lean proof. The lower bounds use written arguments. [105 is sharp if one part is transitive](https://github.com/cyanseek/stepwise-irregular-girth/blob/main/horizon/ONE_PART.md), using additional finite computations. [HorizonMath submission](https://github.com/ewang26/HorizonMath/issues/23). |
| [Signed autoconvolution](https://github.com/cyanseek/signed-autoconvolution) | A smaller exact upper witness and a single-file lower proof improving $68/59$ to $111/92$. Both short lower bounds remain below Tomar’s $4/3$. | [Upper replay](https://github.com/cyanseek/signed-autoconvolution/tree/main/lean), [merged contour proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1241), [harmonic test](https://github.com/cyanseek/signed-autoconvolution/blob/main/lean/HARMONICS.md) and its [merged Lean proof](https://github.com/daniel-munro/leaps-in-bounds/pull/1244). A [stronger conditional candidate](https://github.com/cyanseek/signed-autoconvolution/tree/main/transfer) separately relies on a large external computation. |
| [Abelian squares on a circle](https://github.com/cyanseek/circular-abelian-squares) | [Exact counts under two odd multipliers](https://github.com/cyanseek/circular-abelian-squares/blob/main/OddScaling.md) and [invariance under admissible coprime strides](https://github.com/cyanseek/circular-abelian-squares/blob/main/CoprimeStride.md). | Lean proofs and direct counts cover [sparse and locally balanced gaps](https://github.com/cyanseek/circular-abelian-squares/blob/main/SparseGaps.md) and [families with isolated letters](https://github.com/cyanseek/circular-abelian-squares/blob/main/IsolatedLetters.md). The general endpoint remains open here. |

## 中文阅读顺序

想看方法，先读[四组手稿分析](december-2026/)。想核对形式化的范围，可以逐项打开[目标和实现对照表](december-2026/links.md)。这几项独立研究共用一个问题。现有估计在哪种情况下必须取等，哪一步还留有余量？

[四色有限并数](finite-unions/Four.md)正好取等。把一个点挪到另一边，颜色计数仍须完全相同，染色因此只能取决于集合大小。到了[五色问题](finite-unions/)，两边合计允许有一个空位。仍能保证有一边的计数完全固定，再利用互换两点的奇偶性得到矛盾。

[图论结果](https://github.com/cyanseek/stepwise-irregular-girth/tree/main/horizon)把构造与最优性分开。105 个点的例子有 Lean 证明。要证明它最小，目前还需要一侧具有传递对称性。去掉对称性和正则性之后，能证明的下界是 37。

[自卷积的谐波证明](https://github.com/cyanseek/signed-autoconvolution/blob/main/lean/HARMONICS.md)把不同频率的误差写成对同一个非负函数的积分，再合起来估计。它不依赖大型外部证书。[环形词的换步证明](https://github.com/cyanseek/circular-abelian-squares/blob/main/CoprimeStride.md)则只保留类型总数，固定长度的计数可以改变。后一个区别决定了它能用来处理哪一部分猜想。

The notes and code were developed with OpenAI Codex. These are independent contributions. The linked papers, benchmarks and repositories identify their authors, statements and datasets.
