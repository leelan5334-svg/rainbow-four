# 树乘积图的彩虹四项

[第 21 项补充](../../research/frontier.md)将精确值和起点保证推进到 21。下文的前 20 项及手稿保留原有范围。

**恢复研究后的进展。** [延长定理、完整三点例外和复核结果](extension/README.md)证明，至少四个标记点各用独有色、其他点共用背景色时，任何无彩虹染色都可沿原样无限延长。结合已有精确值，若 $1\le L\le20$ 且 $M\ge L$，必有 $a_M\ge a_L$。一般染色下的全序列单调性仍未解决。

[十二页图解 PDF](output/pdf/RainbowFour.pdf) · [图论英文稿](output/pdf/punctured-progressions.pdf) · [三数平均英文稿](output/pdf/ternary-averages.pdf) · [两份源码](paper/README.md) · [显式界证明](证明.md) · [双向比较](等价定理.md) · [三数平均](三数平均.md) · [任意项数](任意项数.md) · [小图精确值和 34 点构造](有限结果.md) · [Lean 主定理](lean/RainbowFour.lean) · [公理审计与枚举记录](verification/full.txt) · [原文、反例和查重](references/README.md)

[新增的双层构造](../../交付/双层构造/README.md) · [新颜色数与精确值续表](../../交付/延长树臂/README.md) · [独立题面及复核](../../VERIFY.md)

**已经解决增长问题。** 设 $T_L$ 从中心伸出四条各有 $L$ 条边的路径。在 $T_L\square P_2$ 上，令 $a_L$ 为强迫出现彩虹四项的最少颜色数。彩虹四项只要求按某种顺序排列后，连续三段的最短路距离相等，四种颜色互异。对正整数 $L$，

$$
\boxed{\quad L e^{-(4+\log 2)\sqrt{\log L}}\le a_L\le 10r_3(L)+3.\quad}
$$

**进一步，对所有充分大的 $L$，**
$$
\boxed{\qquad a_L\ \ge\ L\exp(-C_*\sqrt{\log L})\ \ge\ L\exp(-2.751\sqrt{\log L}),\qquad
C_*=2\sqrt{2\log(2500/971)}.\qquad}
$$
[三数平均的证明](三数平均.md)还给出对每个 $L\ge1$ 成立的 $(1+\sqrt{\log L})L\exp(-C_*\sqrt{\log L})\ll a_L$。这里的隐常数是绝对常数，可能很大。上面的两个无前因子下界要区分适用范围，第一行对每个正整数成立，第二行用于渐近估计。

这里 $r_3(L)$ 是 $L$ 个连续整数中不含非平凡三项等差数列的最大集合大小，$\log$ 是自然对数。因此

$$
a_L\longrightarrow\infty,\qquad
\frac{\log a_L}{\log L}\longrightarrow 1,\qquad
\frac{a_L}{L}\longrightarrow 0.
$$

也就是说，它最终超过每个固定的 $L^\alpha$（$\alpha<1$），但在 $L$ 中所占的比例趋于零。**这三个极限和以上各条界都已经用 Lean 4.36.0 与 Mathlib 无条件证明。** 还得到了 $a_1=5$ 和对所有 $L\ge1$ 的 $a_L\ge5$。没有确定任意 $L$ 的精确值，也没有确定次幂以下因子的最优形式。

## 增长阶还可以归结为一个整数极值量

令 $B_k(n)$ 表示从 $n$ 个连续整数中选数，使任何整数 $k$ 项等差数列至多有 $k-2$ 项被选中时的最大选取数。特别地，$B_4(n)$ 同时避开 $x+y=2z$ 和 $x+2y=3z$ 的非平凡解。我们又得到
$$
\boxed{\qquad B_4(L)+2\le2B_4(\lceil L/2\rceil)+2\le a_L\le1536B_4(L)+3.\qquad}
$$
所以 $a_L=\Theta(B_4(L))$。[双层构造](../../交付/双层构造/README.md)在一条直径上每隔四格放置候选点，在两层分别使用独有颜色，从而加强先前的单层下界。[双向比较的证明](等价定理.md)从任意无彩虹染色中提取整数集。先按各色出现次数分组，随机作仿射置换，把同色点隔开，再用四进制复制使不同尺度的估计可以求和。加强的下界有[补充 Lean 证明](../../交付/双层构造/Diameter.lean)，上界有[项目 Lean 证明](lean/RainbowFour/Comparison.lean)。这并未确定 $B_4(L)$ 的精确渐近式。

这个论证在整数区间上给出与项数无关的常数。对每个 $k\ge4$，无彩虹 $k$ 项的染色至多用 $192B_k(n)$ 色。对固定的臂数、固定的非空有限连通第二因子，强迫彩虹 $k$ 项的颜色数也与 $B_k(L)$ 同阶。进一步，把任意固定连通图的每条边替换为路径，即使原图含环，各边长度不同，同一增长阶仍由最长替代路径的长度决定。区间、等臂树与一般细分图三种结果均已在 Lean 中核验。参见[等价定理及代码索引](等价定理.md)。

另有覆盖任意项数的[Rankin 型下界](任意项数.md)。令 $h=\lceil\log_2(k-1)\rceil$，则对固定 $k\ge4$ 有 $B_k(N)\ge N\exp(-C_k(\log N)^{1/h})$。其中 $k=6$ 起可以把平方根换成立方根，$k=10$ 起可以换成四次方根。

## 先读哪一段

- 想最快看懂为什么发散，读[第 1 至 3 节](证明.md)。若 $4^m\le L$，只要在一条臂上按四进制放置 $2^m$ 个独有色点，就有 $a_L\ge 2^m+2$。
- 想看最强的下界，读[三数平均](三数平均.md)。这份构造同时排除 $x+y+z=3w$ 的所有非平凡解，由此得到 $C_*=2.750591998\ldots$。较短的数位法、薄球壳法和上界见[主证明第 4 至 6 节](证明.md)。
- 想核对最小例子，读[第 7 节](证明.md)。任意至少两叶的普通星图和 $P_2$ 的乘积都恰需 5 色。独立枚举在 $L=1$ 时找到 50 个无彩虹的四色划分，颜色重命名只计一次。
- 原猜想已有公开小反例。这里解决的是随枝长变化的问题。文献中的整数构造还需要留意进位，[出处和具体反例](references/README.md)已单独记录。
- 想看小图的精确值和较强的具体构造，读[有限结果](有限结果.md)和[延长树臂的续表](../../交付/延长树臂/README.md)。精确值已经计算至 $L=20$。其中 $a_1$ 有 Lean 证明，$L=2,\ldots,20$ 使用穷举。一份同时使用两层四臂的 35 色方案对每个 $L\ge64$ 都有效。

## 形式化覆盖范围

| 文件 | 已核验内容 |
|---|---|
| [Core.lean](lean/RainbowFour/Core.lean) | 正整数最小值、满射染色、合并颜色、四个位置的分类、一般距离条件下的转移 |
| [Metric.lean](lean/RainbowFour/Metric.lean) | 从图的邻接关系证明最短路公式、乘积距离、树臂和双层图模型 |
| [Digits.lean](lean/RainbowFour/Digits.lean) | 无进位编码、四进制集合、同一平方和层上的两种加权平均 |
| [Bounds.lean](lean/RainbowFour/Bounds.lean) | 显式近线性界、发散、任意有限连通第二因子 |
| [Upper.lean](lean/RainbowFour/Upper.lean) | 首次出现位置、三类分组、补前项、Roth 数上界和次线性 |
| [Star.lean](lean/RainbowFour/Star.lean) | 奇偶染色与普通星图乘积的精确值 |
| [Punctured](lean/RainbowFour/Punctured.lean) · [Isolation](lean/RainbowFour/Isolation.lean) | 避让集极值、无进位复制、隔离标签和补缺项 |
| [Sampling](lean/RainbowFour/Sampling.lean) · [Comparison](lean/RainbowFour/Comparison.lean) | 双计数、按频数求和、四项区间和树乘积的双向比较 |
| [Witness.lean](lean/RainbowFour/Witness.lean) | 34 个独有色点的距离判据与对所有 $L\ge64$ 的 $a_L\ge36$ |
| [Pattern](lean/RainbowFour/Pattern.lean) · [KAmplify](lean/RainbowFour/KAmplify.lean) · [KComplete](lean/RainbowFour/KComplete.lean) | 任意 $k$ 的整数缺项定义、成倍复制、两端和内部补项 |
| [KExtract](lean/RainbowFour/KExtract.lean) · [KBound](lean/RainbowFour/KBound.lean) | 仿射回拉、隔离计数、所有 $k\ge4$ 的区间比较 |
| [KSpan](lean/RainbowFour/KSpan.lean) · [KGraph](lean/RainbowFour/KGraph.lean) · [KTransfer](lean/RainbowFour/KTransfer.lean) | 折返的跨度限制、满射图染色与短距离条件下的转移 |
| [KProduct](lean/RainbowFour/KProduct.lean) · [KPaths](lean/RainbowFour/KPaths.lean) · [KSubdivision](lean/RainbowFour/KSubdivision.lean) | 任意臂数与第二因子、四项定义等价、含环图的细分 |
| [RankinDigits](lean/RainbowFour/RankinDigits.lean) · [RankinInterpolation](lean/RainbowFour/RankinInterpolation.lean) | 任意有限族有理数下标，带正负系数的插值关系逐位成立 |
| [RankinNorm](lean/RainbowFour/RankinNorm.lean) · [RankinShell](lean/RainbowFour/RankinShell.lean) | 平方和最高次项不消失，平移层的精确计数 |
| [RankinDyadic](lean/RainbowFour/RankinDyadic.lean) · [RankinBound](lean/RainbowFour/RankinBound.lean) | 整数递归和全区间上的多项式避让下界 |
| [RankinPattern](lean/RainbowFour/RankinPattern.lean) · [RankinGraph](lean/RainbowFour/RankinGraph.lean) | 同时避开全部缺项位置，区间、等臂树和无岔路路径乘积上的下界 |
| [Torus](lean/RainbowFour/Torus.lean) · [TorusDistance](lean/RainbowFour/TorusDistance.lean) | 排除负进位、加权能量、折叠变换后的坐标分离 |
| [TorusProfile](lean/RainbowFour/TorusProfile.lean) · [TorusBins](lean/RainbowFour/TorusBins.lean) | 分段多项式证书与有限网格计数 |
| [TorusGrid](lean/RainbowFour/TorusGrid.lean) · [TorusMass](lean/RainbowFour/TorusMass.lean) | 平移后的等距网格、逐位计数与共同平移 |
| [TorusShell](lean/RainbowFour/TorusShell.lean) · [TorusBound](lean/RainbowFour/TorusBound.lean) | 同能量层避开三数平均，最优化及原图的 2.751 下界 |
| [RainbowFour.lean](lean/RainbowFour.lean) | 平方根界、两个比值极限、最终超过所有固定小于 1 的幂 |

独立的薄球壳估计和引用外部定量 Roth 界后的推论属于纸笔部分。任意项数的 Rankin 型下界、三数平均构造及其更强的四项下界已完整形式化。本题原项目的 189 条定理、[独立题面与等价性](../../交付/原题核对/Answer.lean)等 13 条补充定理和双层构造的 10 条定理只依赖标准的 `propext`、`Classical.choice`、`Quot.sound`，没有引入未证整数引理。

[英文稿与图解](paper/README.md)记录的是第一版证明。最新比较系数、后续有限值和 本仓库 239 条定理的复验见[补充导读](../../VERIFY.md)。

## 一键复核

在工作区根目录的 PowerShell 运行

~~~powershell
& .\problems\RainbowFour\verify.ps1
~~~

`-LeanOnly` 跳过 Python 小图检查，`-Record` 在全套通过后刷新 [verification/full.txt](verification/full.txt)。脚本校验全部 9 个锁定依赖的 Git 版本，按依赖顺序重编本题所有模块，将警告视为错误，再执行 [Audit.lean](lean/Audit.lean)。对象只写入本题 `.build`。默认只读使用本机已有的 `.lake/packages` 缓存，不引用其他题目的证明。

换机器时可在 [lean](lean) 中按 `lean-toolchain`、`lake-manifest.json` 配置 Lake 依赖及 Mathlib 缓存，再运行 `lake build` 和 `lake env lean Audit.lean`。也可将 `RAINBOW_PROJECT` 指向已有 `.lake/packages` 的项目，用 `RAINBOW_LEAN` 指定 Lean 可执行文件，运行 `python tools/verify.py`。本机实际核验走直接编译路径。

[独立检验程序](tools/check_graph.py) 只需 Python 标准库。它从边表做 BFS，对 $L=1$ 枚举所有颜色划分并提前剪去已经出现彩虹的分支，对 $L=64$ 检查全部 681,744 个可能为彩虹的有序四元组。后者只检查一种指定染色，并不求 $a_{64}$ 的精确值。

[34 点检验](tools/check_witness.py)从边表重建两层图，遍历 $L=64$ 的全部 6,522,632 个有序四项。[有理数检验](tools/check_averages.py)用 Bernstein 基独立核对增长证书，并枚举三个圆网格上的 940 个平均关系。[插值检验](tools/check_rankin.py)枚举 118 种下标与次数的组合，覆盖不连续下标、重复值和有理数下标。上述四项 Python 核对均包含在默认复核中。另有耗时较长的[小图精确枚举](tools/small_exact.py)，可在本题目录中运行 `python tools/small_exact.py --end 6` 快速抽查，或执行 `python tools/small_exact.py` 重现[完整枚举表](verification/small.txt)。后者需要支持 128 位无符号整数的 Clang 或 GCC。
