# A New Exact Rational Series for the Square-Lattice Site Percolation Threshold: An Independent Random-Walk Approach

正方格位点渗流临界概率的一种新精确有理数级数 · 独立随机游走方法

Haitian Sun · Independent Researcher, China

[Zenodo v2](https://zenodo.org/records/25653159) · [v1](https://doi.org/10.5281/zenodo.25652358) · [版本记录 / Changes](CHANGELOG.md)

[论文 / Paper](https://zenodo.org/records/25653159/files/ant.pdf?download=1) · [LaTeX](https://zenodo.org/records/25653159/files/ant.tex?download=1) · [Lean](https://zenodo.org/records/25653159/files/Ant-Lean-4.24-review.zip?download=1) · [校验 / Checksums](sources.sha256)

## 中文

我们独立构造了正方格位点渗流临界概率的精确有理数级数。第 n 项只需单个惰性随机游走到第 n+1 步的水平位移二阶矩，计算无需预设临界概率或枚举格动物列表。对二阶差分作对数变换，再对所得多项式的相邻差积分，即得到各项。十字母字串按长度分组后级数绝对收敛，逐字串取绝对值求和则发散。两条主定理均已用 Lean 形式化。

克隆本仓库或解压 Lean 包。准备 Lean 和 mathlib v4.24.0、Python 3.10 或以上版本。在已构建依赖的 mathlib 根目录执行下方命令，将路径换成本仓库或解压目录中脚本的绝对路径。验证脚本在临时目录重建 194 个模块。负例应被拒绝，最后应显示 VERIFIED 并返回 0。

## English

We give an independent random-walk construction of an exact rational series for the square-lattice site percolation threshold. Term n uses only horizontal mean-square displacements through step n+1, averaged over a lazy walk and its environment. Neither bounds on the threshold nor lists of lattice animals enter the computation. A logarithmic transform of second differences yields polynomials whose successive differences integrate to the series terms. The ten-letter expansion converges absolutely by word length, while the sum of individual absolute weights diverges. Both main theorems are formalized in Lean.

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
