# 正方格上的蚂蚁 · An ant on the square lattice

Haitian Sun · Independent Researcher, China
[Zenodo · v1 · DOI 10.5281/zenodo.25652358](https://doi.org/10.5281/zenodo.25652358)
[论文 / Paper](https://zenodo.org/records/25652358/files/ant.pdf?download=1) · [LaTeX](https://zenodo.org/records/25652358/files/ant.tex?download=1) · [Lean](https://zenodo.org/records/25652358/files/Ant-Lean-4.24-review.zip?download=1) · [校验 / Checksums](sources.sha256)

## 中文

一只蚂蚁在随机开放的正方格上行走。我们用它走有限步后的水平位移二阶矩构造位点渗流临界概率的有理级数。计算第 n 项只需到第 n+1 步，无须预先知道临界概率。十字母展开必须先按长度求和，再取绝对值。逐字取绝对值会发散。

克隆本仓库或解压 Lean 包。准备 Lean 和 mathlib v4.24.0、Python 3.10 或以上版本。在已构建依赖的 mathlib 根目录执行下方命令，将路径换成本仓库或解压目录中脚本的绝对路径。验证脚本在临时目录重建 194 个模块。负例应被拒绝，最后应显示 VERIFIED 并返回 0。

## English

We recover the square-lattice site threshold from finite-time horizontal mean-square displacements of a lazy random walk. Term n uses moments through time n+1. The rational series converges absolutely after grouping signed words by length. Summing absolute weights of individual words diverges.

Clone this repository or unpack the Lean archive. Use Lean and mathlib v4.24.0 and Python 3.10 or later. From the mathlib root with dependencies built, substitute the absolute path to the extracted script.

~~~sh
lake env python -X utf8 /absolute/path/to/verify.py
~~~

The verifier rebuilds 194 modules in a fresh directory. Expect a deliberate negative test to fail, then VERIFIED and exit code 0. See [verification notes](README.txt).

## 证明与许可 / Proof and licensing

主定理 / Main theorem — Ant.Site.Paper.fullStatement in [PaperSpec.lean](PaperSpec.lean).

作者负责研究方向和验收标准。Codex 参与推导、计算、查重、审阅、写作及形式化。内核验证与外部同行评审是两项不同的检查。

The author directed the research and review criteria. Codex contributed mathematical arguments, computation, literature searches, review, writing and formalization. Kernel verification is distinct from external peer review.

论文及文档 / Paper and documentation — [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
原创代码 / Original code — [Apache 2.0](LICENSE).
