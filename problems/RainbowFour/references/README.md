# 文献定位与进位反例

[返回主目录](../README.md) · [完整证明](../证明.md) · [Lean 反例](../lean/RainbowFour/Digits.lean) · [独立检算](../tools/check_graph.py)

本次复核以北京时间 2026 年 12 月 27 日为记。下面区分已有结论、本文所需的修正和本题的证明范围。未进行对外投稿或联系作者。

## 原问题和已公开小反例

1. Z. Berikkyzy, J. Miller, E. Sprangel, S. Walker, N. Warnberg, [*Anti-van der Waerden numbers of graph products with trees*](https://www.ejgta.org/index.php/ejgta/article/download/2018/pdf_362#page=17), *Electronic Journal of Graph Theory and Applications* 14 (2026), 273–290，DOI [10.5614/ejgta.2026.14.2.2](https://doi.org/10.5614/ejgta.2026.14.2.2)。期刊页 289 的猜想 5.1 讨论 $k$ 个顶点两两距离为树直径时，乘积是否总有 $\operatorname{aw}=k$。论文主要定理处理三项。这里的 $a_L$ 增长是后续问题。
2. [ProbXiv，评论 1](https://probxiv.com/problems/anti-van-der-waerden-numbers-of-graph-products-with-trees)，2026-08-17，已列出 $K_{1,4}\square P_2$ 的无彩虹四染色。页面标记为模型生成与模型评审。四染色本身可直接检查。不能以本文的最小例子主张首次否定猜想。本文补全的上界给出所有 $s\ge2$ 的 $\operatorname{aw}(K_{1,s}\square P_2,4)=5$。
3. [森林乘积分类](https://arxiv.org/abs/2504.00288)、[路径和环乘积](https://arxiv.org/abs/2612.22574)的主要结果均针对三项。[早期图论稿](https://arxiv.org/pdf/1802.01509#page=12)的星图结果对应普通星图本身，不能直接用作两层乘积的结论。

## 整数构造与一处需要修正的进位

S. Butler 等，[*Rainbow arithmetic progressions*，期刊页 601–604](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2016/0007/0004/JOC-2016-0007-0004-a003.pdf#page=8)，另见 [arXiv 版第 6 页](https://arxiv.org/pdf/1404.7232#page=6)。命题 2.7 用每色一个代表得到 $r_k$ 上界。命题 2.9 使用避开四项中任意三项的集合，并给其余整数染同一色。本文保留这个思路，单独证明跨层和折返情形，又用首次出现位置把路径上的四项上界改成 $3r_3$。

按论文期刊页 602–603 的定义取 $m=3,d=3,\ell=5$，进制 $2d-1=5$，最低位在前。下表三个向量都在 $X_5(3,3)$ 中。

| 数字向量 | 平方和 | 五进制展开的数值 |
|---|---:|---:|
| $(1,2,0)$ | 5 | $1+2\cdot5=11$ |
| $(2,0,1)$ | 5 | $2+25=27$ |
| $(0,2,1)$ | 5 | $2\cdot5+25=35$ |

因此 $S_5(3,3)$ 包含 $11,27,35$，而 $11,19,27,35$ 的公差为 8。这反驳了**命题 2.12 对该原始进制和任意层的字面断言**。缺项 19 的向量为 $(4,3,0)$，它不受原来各位小于 $d$ 的限制。于是 $11+27=2\cdot19$ 在整数上成立，向量上 $(1,2,0)+(2,0,1)\ne 2(4,3,0)$。这正是从整数等式跳到逐位等式时的漏洞。

**修正。** 直接处理 $x+y=2z$ 和 $x+2y=3z$，使每位的三倍都严格小于进制，即 $B\ge3d-2$。此时两类等式都能逐位读出。再用同平方和层的严格凸性即可。这个小反例不否定原论文所追求的 $n\exp(-O(\sqrt{\log n}))$ 型增长率。本文的证明不依赖该命题。`RainbowFour.carry_example` 用内核计算验证了反例。

## 其他依赖与方法

- [Mathlib 的 Behrend 构造，固定版本](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean)提供数位编码、盒中球面计数和取整估计。两种加权关系同时避让的结论在本题中另证。
- [Mathlib 的 Roth 定理，固定版本](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/Corner/Roth.lean)给出 `rothNumberNat_isLittleO_id`。乘积最短路引用 [SimpleGraph.Prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Prod.lean) 的扩展距离公式，再在连通假设下转为自然数距离。
- B. Green, J. Wolf, [*A note on Elkin's improvement of Behrend's construction*](https://arxiv.org/abs/0810.0732)。第 5 节借鉴其随机环面和薄球壳方法，选取边长 $1/3$ 的立方体以处理两种关系。正文完整列出所需估计。
- R. Raghavan, [*Improved Bounds for 3-Progressions*，v3](https://arxiv.org/abs/2603.27045v3)。正文的附加定量上界直接代入该预印本，未声称采用截至目前最优的常数或指数。

## 反向比较

[双向比较](../等价定理.md)采用允许缺项越出整数区间的定义。这样定义的 $B_k(n)$ 是独立于颜色的整数极值量。若只禁止完整包含在给定区间内的数列被选中 $k-1$ 项，把见证按原位置分成两半，就能让每半分别满足这里的条件。因此两种极值量相差至多一倍。反向计数所用的素数由 [Mathlib 的伯特兰定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean)提供。

补检了反 van der Waerden 数与缺项等差数列、颜色频数、仿射抽样的组合关键词。可访问的材料中看到了 Butler 等的独有色构造，没有找到本文从任意无彩虹区间染色恢复避让集、并对所有 $k\ge4$ 使用同一个常数的表述。不同版本和未收录材料仍可能存在相关证明。

## 三数平均与任意项数

- C. Elsholtz、Z. Hunter、L. Proske、L. Sauermann，[改进 Behrend 构造](https://arxiv.org/abs/2406.12290)。C. Elsholtz、A. Roth，[可约集的递归构造](https://arxiv.org/abs/2611.40206)。这两项工作讨论三项等差数列，即两个数的平均，提供了采用环面和分块的背景。
- A. Gu，[保留前一行状态的构造和检验程序](https://github.com/teorth/optimizationproblems/pull/840)。这是线上研究记录。本文借鉴其中用前一行状态控制下一行允许区间的思路。[三数平均](../三数平均.md)处理 $x+y+z=3w$，允许重复，另证四点和引理、分支后的分离、四段函数证书、有限网格及整数转移。证明没有把前述工作的数值输出当作前提。
- K. O'Bryant，[Sets of integers that do not contain long arithmetic progressions](https://arxiv.org/abs/0811.3057)，*Electronic Journal of Combinatorics* 18 (2011), P59。文中的多项式数列方法说明 Rankin 型递归的背景。[任意项数](../任意项数.md)同时处理删除任意一个下标的图样，给出了所用版本的完整推导。

## 查重的限度

查阅了原作者期刊版、arXiv 版本和两篇后续文章、ProbXiv 评论以及整数论文的期刊版和预印本。补查关键词包含 `rainbow 4-AP`、`k-peripheral`、`first occurrence`、`punctured 4-AP`、`Proposition 2.12`、`carry`、`erratum` 和数字例子。专用全文检索接口在本轮不可用，改用可访问的网页、期刊和 arXiv 原文。范围内没有找到直接陈述本题双侧界或同一进位反例的更正稿。三数平均构造还查阅了前述环面方法与公开检验程序。没有完成对所有平均避让问题、其他方程形式与在线手稿的穷尽检索。这个检索结果不保证优先权，也不能排除尚未收录的工作。
