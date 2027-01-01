# 一次成功之后，第二次凭什么还能成功？

**读 OpenAI 2026 年 12 月 31 日发布的四组数学手稿**　·　2027 年 1 月 1 日

牛顿力学那一组里有个值得停下来算的例子。一对天体在不同区域之间飞行，每次交会后速度都更大。假如后一次飞行的距离也随之增加，光有加速，能推出在有限时间内飞到无穷远吗？

设这一段的速度尺度为 $V$、距离尺度为 $r$。在论文的一个六体例子里，取 $r=V^{4/5}$，一次飞行的时间量级就成了 $V^{-1/5}$。若速度按几何级数增加，把所有飞行时间加起来仍是有限的。但这里还有一个容易漏掉的问题。每一次交会都要对准下一个目标，能成功的初始条件会不会越来越少，最后只剩零体积？

作者同时算了能进入下一次交会的相空间通量。这个例子里的可用通量按 $V^{1/5}$ 增长，给反复选取成功轨道留出了余地。作为对照，文中的空间五体例子取 $r=V^9$，通量也增长，一程时间却增长到 $V^8$。后者能给出超线性逃逸，飞行时间之和发散。这两笔账分别解释了**为什么能来得及**以及**为什么可能保住正体积**。它们只说明参数选择的动机，完整论证还要把交会接起来，控制每次损失。[主文第 3–4 页](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf)

这是我从这批论文里学到的第一件事。把结论中最容易丢失的量词先写在纸上，再决定算什么。对上面的题，找到一条爆炸轨道只解决了存在性，论文要回答的是一批正体积的初值能否发生同样的事。

## 四组论文各自改变了什么

以下均按[发布记录](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md)和各篇手稿陈述。作者把这个资料库定位为持续更新的研究材料。下文区分论文声称的结果、能从源码定位的命题和我做过的核对。

### 1　流体。让扩散留下记忆

[9 月的结果](https://openai.com/index/navier-stokes-solution/)允许外力。这次一组五篇论文中，难点变成把推动下一步的机制放回**无外力**方程本身。[形式化目录](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/388.md)同时列出了全空间与三维周期情形下全局光滑性的反例目标。

[第一篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-I-Vorticity-preparation-by-potential-flows-December-28-2026/paper.pdf)先研究一个可以指定的流场。让粒子走出去再沿原路回来。倘若前半程的伸长在后半程被完全倒转，放大一次也没有用。扩散改变了在回程中受作用的涡量分布，运动轨迹复原了，涡量增益仍能留下。第二、三篇分别研究涡层产生的调和场和剪切流中的压力反馈，为把这次放大接到下一尺度做准备。

[第四篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-IV-Stability-of-a-self-sustaining-cascade-December-28-2026/paper.pdf)把这些构件接成能持续的级联。每次空间尺度变小，扩散时间按尺度的平方缩短。最难保证的是偏差不会在反复传递中失控。论文称在任意正黏度下，可在同一个光滑紧支撑速度场附近，分别取 $H^3$、$L^\infty$ 和 $L^3$ 中的开球。对相应无散初值，第一次奇性只出现在一点，时间和位置对数据有 Hölder 连续依赖。这里说的是全空间的稳定性结论。[第五篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-V-Returning-profiles-and-control-across-viscosities-December-28-2026/paper.pdf)进一步给出重新缩放并允许旋转后重复出现的多种轮廓。

**可借用的一步**是把“能造出一次”与“系统会自己再造一次”写成两个命题。在第二个命题里明确写入扰动范围。只检验理想初值，无法得到这个开集结论。

### 2　算术。用同一个动力系统同时解释素数项和零点

函数域上有一条几何曲线可用。数域上能否造出一个空间，让素数以及 $L$ 函数的零点各自有可算的几何意义？[算术张量曲线 I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.pdf)沿用 Deninger 的实流思路。范数为 $q$ 的有限素位对应周期 $\log q$ 的轨道。在素数 2 和 3 处，周期之比已经是无理数，连续时间可以同时容纳两者。若走一圈的作用由矩阵 $A$ 给出，走 $j$ 圈就读出 $\operatorname{tr}(A^j)$。这正是把局部欧拉因子取对数以后出现的数据。

关键难题于是分成两半。局部要造出具有正确返回作用的系数。整体要证明同一空间上的谱确实读出了零点，而且重数也对。[第 VII 篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.pdf)用 Hecke 作用构造系数，把零点的阶对应到一阶调和形式空间的维数。中心化后的酉时间演化给出实频率 $t$，在原来的变量中就是 $1/2+it$。若缺少重数公式，只构造一族位于临界线上的谱值，还不能排除额外零点。

论文的主张包括数域上任意秩一般线性群酉尖点表示的标准完备 $L$ 函数零点结论，以及各处的温和性。[第 VIII 篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.pdf)讨论互反和函子性。核对机器陈述时还要读定义。[第 389 组](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md)中，Grand RH 的比较目标对标准和 Rankin–Selberg 两种数据写出 IncompleteRH，涉及删去有限个地方后正实部半平面内的零点。Ramanujan 目标另写了局部条件，包含球形有限处的归一化 Satake 参数模长为一。把这些定义与传统完整表述相连仍需数学论证。

### 3　真空引力塌缩。把看得见、能延拓和延拓唯一分开

[第一篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf)对四维时空的一组光滑、渐近平坦的真空初值提出两个同时成立的结论。任意大曲率区域发出的光，在各方向最后一个有限 Bondi 时刻前可以到达无穷远。同时，最大柯西发展有连续多种共形不等价的极大光滑真空延拓。观测者在穿越光滑视界时，各阶潮汐读数可以相同，穿过以后很快就能分辨不同延拓。这解释了为什么一个位置上的全部局部读数仍可能不足以决定未来。

[第四篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-IV-Stabilization-by-focused-gravitational-waves-December-30-2026/paper.pdf)给出一个具体的稳定性指标。在固定入射轮廓与标架速率的线性化问题中，经过多次回声总共只损失一阶导数。若每一次都再损失一阶，就不能用同一份有限正则性假设无限重复。[第六篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-VI-Black-hole-formation-and-the-concealment-of-vacuum-singularities-December-30-2026/paper.pdf)固定奇性附近的几何，改变晚到的引力波，区分黑洞形成和奇性被遮蔽的阈值。[形式化目录](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/390.md)分别列出相应目标。这些结论有指定的初值类和延拓正则性。

### 4　牛顿多体。飞得更快和来不及飞完是两个阈值

回到开头的计算。对平面或三维空间中的任意指定正质量，[主文](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf)把两个临界数分开。

| 问题 | 几乎处处的结论 | 有正相体积的例外从何时开始 |
|---|---|---|
| 能否在有限时间内让直径趋于无穷？ | 2 至 5 体几乎处处全局存在 | 6 体起，非碰撞的有限时间逃逸 |
| 全局运动是否仍有渐近速度？ | 2 至 4 体几乎处处存在渐近速度 | 5 体起，两个时间方向都超线性逃逸的完整运动 |

这里的渐近速度指位置除以时间的极限。五体已经足以改变后一行，仍不足以改变前一行的几乎处处结论。主文还依赖配套结果和计算检查。[第 391 组比较目标](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/391.md)把量词和时间范围分开列明。
## 这些方法在小题上能做什么

我用四个不靠上述物理或算术设定的例子检验这套读法。它们是本次另做的研究。下面的联系是研究方法上的归纳，不主张知道模型发现任何一篇论文的实际经过。

**把最强量词留下来。** 给所有非空子集染五色，想找同色的不交两集和它们的并。沿一个排列看前缀，只能利用一次 Ramsey 上界。改为把全集等分，对每半的每种颜色分别取所有排列能达到的最大次数。两边只剩一个计数空位，逼出一侧对任何排列都有同一张颜色计数表。再交换元素就会发生奇偶矛盾。这个方法把仓库可重验的上界从 326 降至 324。[短文](../finite-unions/) · [上游合并的 Lean 证明](https://github.com/daniel-munro/leaps-in-bounds/pull/1238)

**问清哪些量必须完全相同。** 自卷积下界需要把一个正测度的质量略微减小。旧做法在替换时保留两个复频率。如果利用密度上限算出第一次定位还有多少容差，每次就有可能只精确保留当前频率，其余频率只需满足同一误差界。我们算出 256 个弧段和 120 组误差界，并写出对原有外部证书的依赖。若只知道以前的数值结论 $4/3$，推不出这个改进。[有外部前提的候选下界](https://github.com/cyanseek/signed-autoconvolution/tree/43413be7f618fefb98309d2f269e631555c59e26/transfer) · [独立的小型 Lean 下界](https://github.com/cyanseek/signed-autoconvolution/blob/a1fc6bcc599301a1aea4e2b7d05c12c4e050ed06/lean/LOWER.md)

**给构造配一条反方向的论证。** 在相邻顶点距离和恰差一的图中，105 点见证改善了 399 点基准。要说最小，还得解释为何更小的图不存在。增加两侧各自度数恒定、至少一侧有传递自同构作用的条件以后，排除少数候选就能证明这类图中最小值恰为 105。删掉条件后，原枚举会漏掉没有相应对称性的图。[构造和限定范围的最小性](https://github.com/cyanseek/stepwise-irregular-girth/blob/ebed2d4e6582c5d1c94084ce3b902e8133b6e0ca/horizon/BIREGULAR.md)

**再找一组能区分解释的样本。** 奇长环形二元词中，零之间有足够多的 1 时可以控制平方类型数。若只测大间距，局部平衡也可能解释同一结果。长度 359 和 509 的测试词均不平衡，却分别有 328 和 350 类。长度 33 的另一例最小间距只有 2，局部平衡仍保证了目标。偶长交替词 101010 只有一类，提醒我们保留奇长前提。[两条充分条件和 Lean 源码](https://github.com/cyanseek/circular-abelian-squares/blob/c2d80608300e7abe0af7e655d572f58fbe4668d7/SparseGaps.md)

## 哪些“内部”信息公开了

按[仓库说明](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md)，绝大多数结果来自未公布名称的内部模型及同一套流程。约 4,000 道问题、平均每项约 3 小时的 ChatGPT Pro 思考计算量、821 篇稿件、386 个系列和约 42% 的主要结果已形式化，都是整个资料库的口径。稿件和问题没有一一对应关系，不能相除得到解题成功率。

官方列出十份节选的推理摘要，其中没有本批四组。例如[第 159 组摘要](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/reasoning_traces/quasipolynomial-arithmetic-progressions.pdf)展示了如何追查一个近似估计能否达到后续步骤需要的精度。公开资料支持讨论证明设计。训练配方、搜索分支数、内部评审流程和本批实际推理记录仍无法据此确定。

## 核对范围与复算

固定在 [2026 年 12 月 31 日的提交](https://github.com/openai/math/commit/a2bbc6fd79ca59f967fa6599169d1e688ca75185)。逐项核对新增稿件目录和四份形式化说明，选读各组关键原文及配套材料。下表中间一列只计在形式化清单来源字段中出现的论文路径。同一篇可以承载多个主定理，配套稿也可能支持其他文件。

| 系列 | 新稿件数 | 在清单中列为来源的稿件数 | 找到对应实现声明的比较目标数 |
|---|---:|---:|---:|
| 388　无外力流体 | 5 | 5 | 12 |
| 389　算术张量曲线 | 39 | 11 | 11 |
| 390　真空塌缩 | 6 | 6 | 8 |
| 391　牛顿多体 | 5 | 5 | 8 |
| 合计 | 55 | 27 | 39 |

[可点击的 39 对声明](links.md) · [稿件及声明数据](links.json) · [复算程序](index.py)

比较题文件按[官方说明](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/README.md)故意留有待填证明。程序依据[形式化清单](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/formalization.yaml)找实现，去掉目标末尾的占位词并忽略空白，检查声明文本是否与实现开头相符。它接受单行占位与换行证明，拒绝增添假设或改写结论的测试。固定版本的审核字段为 `unchecked`。同形文本不能保证定义、命名空间和依赖项的语义相同。本次没有重新编译 OpenAI 整套 Lean 库，也没有逐篇独立裁决所有论文。

在本目录用 Python 3.10 以上版本运行。无参时从公开仓库读取 69 份固定版本的文本文件。已有包含该提交的本地 Git 仓库时，把仓库目录作为第一个参数。

```sh
python -m pip install PyYAML
python -B index.py
```

本稿使用 OpenAI Codex 辅助整理、撰写和复算。数学结果的归属见各原文。
