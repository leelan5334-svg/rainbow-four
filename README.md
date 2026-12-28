# 树乘积图的彩虹四项

**Rainbow progressions in tree products** · 2026-12-28 复核版

令 $T_L$ 为四条臂各长 $L$ 的树，$a_L$ 为 $T_L\square P_2$ 上迫使出现彩虹四项的最少颜色数。四个顶点互异，只要求连续三段图距离相等。增长问题的答案为

$$
a_L=\Theta(B_4(L)),\qquad \frac{\log a_L}{\log L}\to1,\qquad \frac{a_L}{L}\to0.
$$

$B_k(n)$ 表示整数区间中与每个非平凡整数 $k$ 项等差数列至多相交 $k-2$ 项的最大集合大小。[前 21 项的精确计算](research/frontier.md)给出 $a_{21}=17$。从任意 $L\le21$ 出发，之后各项均不低于 $a_L$。整个序列的单调性待定。另有 $L\ge28$ 时 $a_L\le L-4$ 的计算机辅助推论。

## 阅读顺序

[中文成果摘要](RESULTS.md) · [复核记录和复现方法](VERIFY.md) · [下一步的研究价值](RESEARCH.md)

[综合说明](problems/RainbowFour/README.md) · [双向比较](problems/RainbowFour/等价定理.md) · [三数平均集](problems/RainbowFour/三数平均.md) · [任意项数](problems/RainbowFour/任意项数.md) · [延长与例外](problems/RainbowFour/extension/README.md) · [英文图论稿](problems/RainbowFour/output/pdf/punctured-progressions.pdf) · [英文整数构造稿](problems/RainbowFour/output/pdf/ternary-averages.pdf) · [主定理](problems/RainbowFour/lean/RainbowFour.lean) · [进位反例与来源](problems/RainbowFour/references/README.md)

[延长树臂](交付/延长树臂/README.md) · [双层构造](交付/双层构造/README.md) · [独立题面](交付/原题核对/Question.lean)

## 怎样检查

仓库根目录使用 Python 3.11 或更新版本运行下列命令。第一条仅依赖标准库。第二条需要固定版本的 Lean 4.36.0、Mathlib 和对应检查程序。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[本轮检查记录](review/checks.txt)包含 239 项具名定理的导出指纹和 6 个检查程序对相同证明项的验收结果。[有限计算](review/computations.txt)另列。证明的范围以数学定义及实际导出的声明为准。

研究、证明整理和代码有 AI 参与。本记录不作首创性、平台验收或同行评审认定。相关出处随各篇正文列出。[依赖许可](licenses)保留原有归属。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [rainbow-four](https://github.com/leelan5334-svg/rainbow-four) · 树乘积图的彩虹四项 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。
