# 直接导入 Gaussian 原库的比较证明

本页记录独立于[原比较论文](Comparison.zh.md)的源码验收。Lean 直接导入 [constantterm/gln 的固定版本](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)，使用原库的绝对 Galois 群、标准化代数处所、素点标记、Hecke 系数和交叉测度。OpenAI 一侧[卷 I 的点定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26365)仍是文字层面的输入。这里没有证明完整几何等价。

## 第一次验收 · 37 条定理

### 1. 从独立标记到整个返回群

在 Gaussian 原库的 $\overline{\mathbf Q}$ 上固定有理素数 $p$ 的一个延拓 $v$。写 $\Gamma$ 为原库的绝对 Galois 群，$F_v$ 为它所选的算术 Frobenius，$I_v$ 为该点的惯性群。定义

$$
S_v=\lbrace (j,g)\in\mathbf Z\times\Gamma\mid (F_v^j)^{-1}g\in I_v\rbrace .
$$

[Local.lean](Gaussian/Local.lean) 中的 `localGroup` 证明了子群运算的封闭性，次数零与次数一分别精确地给出原库的 `IsInertia`、`IsFrob` 谓词。这里的点处惯性群通常要与原库中由 $p$ 上全部惯性群生成的闭正规子群区分。

**定理。** 使用 G 的 `Setting E κ S γ` 和 `Zeros.Riemann`。设 $D\le\mathbf Z\times\Gamma$ 的每一片 $D_j$ 紧，$D_1$ 非空且 $D_1\subseteq S_v(1)$。设对每个 $j>0$，$\kappa$ 在时间 $j\log p$ 的限制经 $\gamma$ 映射后几乎处处落在 $D_j$ 的共轭并内。则 $D=S_v$。这是 [Transfer.lean](Gaussian/Transfer.lean) 的 `from_setting`。

**证明。** 先由首次返回的包含和相除得到 $D\le S_v$。固定任意开子群 $U$，取其固定域 $E'$。若 $S_v(j)$ 的某个共轭元素固定 $E'$，则把相应延拓的素理想收缩到 $E'$ 后，该剩余域上的 $p^j$ 次幂映射恒等。由原库的 `exists_degree`，该素理想的剩余次数 $f$ 整除 $j$，其 $j/f$ 次幂的范数等于 $p^j$。因此平凡 Hecke 特征的 Mangoldt 系数实部严格为正。这一步不要求 $E'$ 正规，也不要求 $p$ 未分歧。

若 $D_j$ 不命中 $U$ 的共轭并，上述测度集中条件使作用在 $\Gamma/U$ 上的置换迹几乎处处为零。[原库的系数恒等式](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/CrossingMeasures.lean#L71-L105)给出矛盾。这就取得了[单向检验](ResearchLog.zh.md)所需的全部正性蕴含。

剩下的局部输入也在原库类型上证明。分解群交集的刚性使共轭两个正次标签的元素必须固定共同处所。对任一有限观测，用有限剩余数据的 Frobenius 幂逼近和紧性，得到该共轭元在观测下是 Frobenius 的整数次幂乘以惯性元。另一方面，取阶为 $p^{2j|Q|}-1$ 的单位根，既可在原库中验证标量特征在整片上的值，也可用初等阶数计算排除非预期的幂。应用 [Anchored.lean](Anchored.lean) 的有限群覆盖论证，得到零次片相等，因而所有整数片相等。$\square$

**反向核查。** 只要求首次返回的包含，不要求零次片已满。只有一个首次返回正确并不保证整个一次片都正确。测度集中是一条单独的假设。该定理不能直接应用于一个仅给出模全局惯性正规闭包同余的抽象 `Tied`。

### 2. 标记的测度

[Zones.lean](Gaussian/Zones.lean) 用原来的 `rationalPrimeOfIndex` 反查 $p$ 对应的编号。对每个素数，这给出一个可测映射 $x\mapsto m_p(x)$。相对于原库的 `placesOver A.primes p`，几乎处处有

$$
 A.\mathrm{Selects}(x,u)\ \Longleftrightarrow\ u=m_p(x).
$$

`mark_distribution` 证明该映射保测，目标为原库的 `AlgebraicPrime.lawAt p`，即通过 Galois 作用推前的 Haar 概率。如果另一种密度与这一素除子的密度几乎处处相等，`mark_curve` 将保测结论传递给该密度。两个随机标记有相同的分布仍不足以证明它们在给定耦合下相同。

### 3. 代码与上游依赖

| 新文件 | 主要结论 | 实际使用的上游模块 |
|---|---|---|
| [Places](Gaussian/Places.lean) | 非单位元至多固定一个标准化绝对处所，有限观测分离群元 | [AlgebraicPrimes](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Galois/AlgebraicPrimes.lean) |
| [Local](Gaussian/Local.lean) | 同一局部群及有限观测下的分解 | [Frobenius](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Galois/Frobenius.lean)与[剩余幂逼近](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Abelian/ReferenceVariety/ResidueFrobeniusFixedNumbers.lean) |
| [Cyclotomic](Gaussian/Cyclotomic.lean) | 特征、共轭、重建充要条件及轨道比较 | [GaloisGroup](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Weights/NumberField/GaloisGroup.lean) |
| [Zones](Gaussian/Zones.lean) | 独立选点与推前测度 | [PrimeDivisors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/PrimeDivisors.lean) |
| [Positive](Gaussian/Positive.lean) | 分歧正性 | [EulerFactors](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/EulerFactors.lean) |
| [Transfer](Gaussian/Transfer.lean) | 从交叉测度到单向检验 | [CrossingMeasures](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/CrossingMeasures.lean) |

## 复查

先按 [README](README.md) 准备独立工程与完整的 mathlib 缓存。另取指定版本的 gln 源码，保持 Git 原始行尾。运行命令时把下例的相对路径换成该源码目录。

~~~sh
lake env python verify_gaussian.py --gln ../gln --fresh
~~~

[清单](GaussianSources.json)记录了直接和传递导入的 gln 源文件摘要、依赖和顺序。[验证程序](verify_gaussian.py)默认重编译列入清单的 gln 模块，并对本项目的每个比较模块使用警告即错误和禁用自动隐变量的选项。随后比对[逐定理查询](Gaussian/Audit.lean)，只允许三条标准公理，重放比较声明。加上 `--fresh` 后还从空环境重放整个导入图。携带 `--compiled PATH` 时会复用给定路径中的上游目标文件，须单独保证目标文件对应所核对的源码。详情见[验收记录](Verification.md)。
