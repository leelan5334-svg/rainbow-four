# 复核与复现

## 本轮重新核验的内容

本轮从新的项目对象目录编译。代码和原问题分开审查。检查用的 Lean 版本是 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 提交为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。依赖项版本见[锁文件](problems/RainbowFour/lean/lake-manifest.json)。

- [定理清单](review/roots.txt)共 239 项，导出中每项都有证明体。检查程序为 nanoda_bin, con-leche, con-ron, leanchecker, leanchecker-paranoid, lean4lean。
- 允许的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。这些程序核对同一份导出，不能当作独立审稿。
- [本轮重建日志摘要](review/checks.txt)和[有限检算输出](review/computations.txt)分别保存。导出原文件可重建，不随仓库分发。它的 SHA-256 为 `a9c4925f7b75bf306e4e19dd1208679a05dd6ed795f5b63a7099c771e0e57f79`。

包括主项目 189 项、独立题面 13 项、双层构造 10 项和延长定理 27 项。长度 2 至 21 的上界依赖 C 与 Python 穷举，三标记点例外的完整分类是纸笔推导。单调性只证明了部分起点。

精确值检算使用支持 _BitInt(192) 的 Clang。第 18 至 21 项分别执行两种搜索次序。[新增一项](research/frontier.md)可按单独提供的命令重算。有限检算和 Lean 的一般结论分开记录。

## 重现

**快速核对。** 在根目录执行 `python -B -X utf8 tools/check_package.py`。脚本核对 [MANIFEST.sha256](MANIFEST.sha256)、仓库内相对链接及选定数值例子。无需网络。校验和只用于核对内容一致性。

**一般证明。** 安装 Git 和指定版本的 Lean。在 `problems/RainbowFour/lean` 准备锁定的包和编译缓存，可运行 `lake exe cache get`。也可把环境变量 `PREP_LEAN_PROJECT` 设为已有相同版本的环境目录，其下须有 `.lake/packages`。`REPLAY_BIN` 可指定包含 leanexport 和检查程序的 Lean 发行版 bin 目录。

回到仓库根目录，从以下两条中任选一条。第一条仅用 leanchecker 重放，第二条执行本次登记的所有程序。`--replay none` 仍会编译、导出并检查定理与公理清单，但跳过外部内核重放。首次运行时不要加 `--reuse-build` 或 `--reuse-export`。

~~~text
python -B -X utf8 tools/check_lean.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

**补充计算。** 从根目录进入项目目录后可运行下列单项核查。若核对 PDF，需安装 pypdf 和 pdfplumber。个别枚举可能花费较长时间。复核记录所用系统为 Windows，未声称已经在其他操作系统执行过同一套流程。

~~~text
cd problems/RainbowFour
python -B -X utf8 tools/check_averages.py
python -B -X utf8 tools/check_rankin.py
python -B -X utf8 tools/small_exact.py
python -B -X utf8 extension/check.py
python -B -X utf8 ../../交付/延长树臂/certify.py
python -B -X utf8 ../../交付/延长树臂/further.py 18/1 18/2 19/1 19/2 20/1 20/2
~~~

文件组织和相对路径为独立仓库调整过，Lean 证明源码与复核输入逐字节核对。运行产生的 .build 文件均不纳入版本控制。
