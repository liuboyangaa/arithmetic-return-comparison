# 直接导入 Gaussian 原库的比较证明

本页记录独立于[原比较论文](Comparison.zh.md)的源码验收。Lean 直接导入 [constantterm/gln 的固定版本](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)，使用原库的绝对 Galois 群、标准化代数处所、素点标记、Hecke 系数和交叉测度。OpenAI 一侧[卷 I 的点定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26365)仍是文字层面的输入。这里没有证明完整几何等价。

**当前最强的 Gaussian 曲线结论。** 在原库的曲线背景中，给定其 `Matches` 条件，即可对每个素数在曲线权测度下几乎处处重建唯一绝对处所和整个投影稳定子。第一轮中的额外假设在第二轮逐一消去。直接阅读 [主定理](Gaussian/Main.lean) 或下方的定理 G。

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

## 第二次验收 · 从原库的匹配条件推出整个返回群

本节补足第一轮的独立输入，主定理在 [Main.lean](Gaussian/Main.lean)。记 $Z$ 为原库的流群，$L$ 为其线性几何环境，$c$ 为曲线。$H_x$ 是处所 $x$ 的稳定子，$\gamma:Z\to\Gamma$ 为连续同态。记 $\pi_\gamma(z)=(\mathrm{pos}(z),\gamma(z))$。

**定理 G。** 在原库的 `World`、`Sheaves`、`Places`、`MovingDivisors`、`Graphs`、`GraphBoxes` 上下文中，设 `Matches γ c`。那么 $\gamma$ 在零时间核上已经满射。对每个有理素数 $p$，在 $\mu_{c,p}=\max(\mathrm{ord}_{c,p},0)\,d\mathrm{vol}$ 下几乎处处，存在唯一的 $p$ 上绝对处所 $v$，同时满足

$$
\begin{aligned}
D_{x,p}&=\{(j,\gamma(z))\mid z\in H_x,\ \mathrm{pos}(z)=j\log p,\ j\in\mathbf Z\}=S_v,\\
\pi_\gamma(H_x)&=\{(j\log p,g)\mid(j,g)\in S_v\}.
\end{aligned}
$$

这两行及 $v.p=p$ 就是 `Realizes` 的内容。可先选择满测集，再在其中任一点同时取任意次数和任意覆盖。素数 $2,3$ 均包括在内。量词是对每个 $p$ 分别依其权测度，并未声称一个点有所有这些基本周期。

**输入核查。** [Matches 的定义](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/Defs.lean#L17-L22) 已要求算术曲线条件。每给定一个有限 Galois 域 $E$，对于所有充分大的素数 $p$，还要存在一个赋值点，基本周期为 $\log p$，且其所有首次返回在 $E$ 上与某个算术 Frobenius 一致。界限可依赖 $E$。这是一项有实质内容的局部输入。点可依赖 $p,E$，没有指定独立标记，没有要求每个加权处所都满足它，也没有要求在分歧层或全部有限层共用同一个绝对处所。它与本定理的结论之间仍有距离。

### 证明

**一、从系数得到满射。** [Pole.lean](Gaussian/Pole.lean) 使用上游的 [函数方程刚性](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/FunctionalEquationRigidity.lean)。两套满足 `Completes` 的数据若在充分大素数的所有正次幂上一致，系数差的对数级数在 $\Re s>0$ 收敛。连同无穷处项及仿射项得到全纯函数 $D$。在 $\Re s>1$ 有
$$
(s(s-1))^m F(s)=(s(s-1))^r G(s)e^{D(s)}.
$$
原库的 `Completes.eq_mul` 又给出 $F(2)=G(2)e^{D(2)}$。这里必须使用完成函数的条件，单凭右半平面上的等式不能相消。由 $F(2)\ne 0$ 推出 $2^m=2^r$，故 $m=r$。

取任意开子群 $U\subset\Gamma$。用 $\Gamma/U$ 的置换表示和固定域的平凡 Hecke 特征比较。原库的显式公式把零时间核上置换特征标的 Haar 平均识别为上述阶数，平凡特征给出的上界为 $1$。若 $\gamma(\ker\mathrm{pos})\subset U$，每个核元素都至少固定一个陪集，因而平均值恰为 $1$。连续性及 Haar 测度的满支撑使单位元的固定点数也等于 $1$，即 $U=\Gamma$。紧像若为真子群，可经有限商分离并包含于某个真开子群，矛盾。由 [Motion.lean](Gaussian/Motion.lean)，$\pi_\gamma$ 满射且为商映射。

**二、从正时间支撑恢复局部性。** 原库的 [Matches.setting](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/Main.lean#L33-L50) 与 [PrimeLengths](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Crossings/PrimeLengths.lean#L215-L224) 给出交叉测度及几乎处处的基本周期。所需 `Zeros.Riemann` 由原库证明项 `Zeros.riemann Main.riemann` 提供。它在此是实际导入的定理，核验范围以本项目导入图为限。

[Reconstruction.lean](Gaussian/Reconstruction.lean) 用局部交叉测度的支撑刻画非单位稳定子。通过测度的分解和可数个时间层的交，可保证分点测度在每个指定时间层上几乎处处落入总切片的支撑。对一个给定的正时间稳定子，在它的小邻域中，其他稳定子的时间差小于基本周期，只可能为零。此邻域的正质量和支撑的闭性将上述几乎处处结论提升到每个正时间稳定子。这一步避免了对不可数个群元逐个取满测集。

[Reverse.lean](Gaussian/Reverse.lean) 把非零的素理想幂项反推为局部命中。将对应素理想提升到代数闭包，取固定该数域的剩余 Frobenius，再按理想幂次迭代。结合第一轮的正向推导，结论对非正规域及分歧素数有效。[Support.lean](Gaussian/Support.lean) 利用非负、局部常值的置换特征标把任意支撑点的开子群命中传给局部群。仅在确定圆分标量时使用原库对全局惯性正规闭包的同余。假定某个支撑值不在局部切片的共轭并内，紧性给出分离它的有限商。上文的圆分时钟在该商中排除错误的幂次，与开子群命中矛盾。故次数 $j>0$ 的每个稳定子标签都在某个 $p$ 上处所具有剩余作用 $u\mapsto u^{p^j}$。此时处所仍可随元素变化。

**三、排除混合处所。** [Mixed.lean](Gaussian/Mixed.lean) 给出一个直接的算术证明。若两个首次返回 $x,y$ 分别在不同的 $v,w$ 上是 Frobenius，取代数整数 $a$ 在 $v$ 处非零模素理想而在 $w$ 处为零。需要交换两者时，后面的论证也适用于反序相乘。取 $r\ge 2$ 使每个绝对 Galois 元的 $r$ 次幂固定 $a$，令
$$
m=p^r-1,\qquad \zeta\text{ 为本原 }m\text{ 次单位根},\qquad
b^m=1+(\zeta-1)a^m.
$$
在任一 $u\mid p$，对 $a$ 用该处的 Frobenius，得 $\bar a^{p^r}=\bar a$，故 $\bar a^m\in\{0,1\}$。于是 $b$ 处处为单位，$\bar b^m\in\{1,\bar\zeta\}$。在 $v,w$ 处用剩余作用，结合 $p\nmid m$ 时单位的 $m$ 次根的单根性，得到 $x^r b=\zeta b$、$y^r b=b$。两者的积使 $b$ 乘 $\zeta$。若该积在任何 $u$ 上有次数 $2r$，模 $u$ 的倍数必为
$$
(\bar b^m)^{p^r+1}\in\{1,\bar\zeta^2\},
$$
两者都不等于 $\bar\zeta$。这里 $m>1$，也覆盖 $p=2$。矛盾表明首次返回全部落在同一处所。存在首次返回，加上非单位元不能固定两个不同处所，保证其唯一性。

**四、恢复全部标签。** [Concentration.lean](Gaussian/Concentration.lean) 对每个固定基本周期为 $\log p$ 的点，应用原库的单轨道交叉下界。对所有 $j>0$，次数 $j$ 的共轭并至少承载 $\log p$ 的质量，恰好是整个切片质量。因此第一轮定理中的集中性成立。这里使用的是质量下界和总量相等，没有给单点的条件分布预设 Haar 性。稳定子闭且时间映射的紧集原像紧，给出切片紧性。套用第一轮结论得到 $D_{x,p}=S_v$，再利用周期整除性重组运动像。上述各步最后在 [Curve.lean](Gaussian/Curve.lean) 和 [Main.lean](Gaussian/Main.lean) 汇合。

### 独立标记和张量曲线

* 对任一 `Zones` 结构 $A$，假定它在 $p$ 上的素除子阶数与 $c$ 的阶数几乎处处相同。`zone_criterion` 证明了以下两件事等价。其一，在该处所测度下几乎处处，每个首次返回都是独立选出之点上的真实 Frobenius。其二，该标记几乎处处就是定理 G 的唯一处所。第一件事用的是点处惯性群，不能直接用正规闭包替代。
* `compare_at_prime` 比较任何满足 [Marked 的原定义](Comparison.lean#L530-L541) 的另一侧 $N$。要求运动投影为商映射，周期为整数倍且首次返回存在，稳定子各时间片紧，并且首次返回像恰是 $v$ 的全体算术 Frobenius。则整群与整个运动像相等。各自按运动核约化后的轨道有唯一的同胚，将运动相同的代表送到同一对应类。最后的唯一性包含基点条件。
* [卷 I 的点定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26365) 与[比较正文](Comparison.zh.md)说明如何在文字层面读出张量曲线一侧的输入。Lean 验证的是对任意满足这些条件的 $N$ 的结论，没有在 Lean 内构造 OpenAI 的底层曲线。约化齐性空间也未被识别为未经约化的全空间。

### 闭子群、无穷扩张与惯性

对任意闭子群 $H\le\Gamma$、$a\in\Gamma$ 及 $j\ge0$，[Closed.lean](Gaussian/Closed.lean) 证明
$$
aH\cap S_v(j)\ne\varnothing
\quad\Longleftrightarrow\quad
\forall b\in\mathcal O_{\overline{\mathbf Q}}^H,\quad
a b\equiv b^{p^j}\pmod{\mathfrak p_v}.
$$
正向取任一提升即可。反向用原库 `exists_comp_eq` 对两个满的剩余环同态应用不变元判据，选出同一个 $h\in H$ 使 $a h$ 在全部代数整数上满足同余。对固定域 $K$，不变整数正是 $\mathcal O_K$ 的像。不要求 $K$ 有限或正规。在 Galois 情况得到 $\mathrm{Gal}(K/\mathbf Q)$ 中剩余作用的精确像，特别地，$j=0$ 给出惯性群的满像。

对于向下有向的任意非空闭子群族 $H_i$，若每层的 $aH_i$ 都有提升，则 $a(\bigcap H_i)$ 也有提升。证明在紧切片中使用有限交性质。更一般地，兼容的有限层陪集本身在紧群中有公共代表，再应用该结论。后一句是从同样的紧性在纸面上推出，`inter_lifts` 的 Lean 版本使用固定的 $a$。这不涉及任意高阶几何对象的下降。

[Inertia.lean](Gaussian/Inertia.lean) 在 $p^n$ 次圆分域利用全分歧给出整个有限 Galois 群的像。取 $n=2$ 即可保证 $I_v$ 对每个 $p$ 都非平凡。非单位元至多固定一个处所，所以 $I_v\subseteq I_w$ 当且仅当 $v=w$。据此，原来抽象的自然变换分类可直接用于这些绝对处所。惯性轨道函子间的自然变换恰由满足 $a v=w$ 的 $a\in\Gamma$ 给出，两个元给出同一变换当且仅当相差左侧的 $I_w$ 元。每个变换皆可逆并与所有整数次数的返回相容。

### 反向核查

最容易混淆的三处是量词、局部性和几何对象。支撑论证先控制正整数时间的全部群元，再排除不同绝对处所，最后才恢复零次和负次。任何单次迹的平均都不能独自承担这三步。取闭子群交时，提升的是有兼容陪集条件的数据。整个证明给出运动像及其约化轨道，尚未把核、原始点的全部附加数据、层范畴或交理论一起恢复。

## 后续进展 · 投影刚性

[定理 R1–R3](Rigidity.zh.md) 从逐元素固定域搬运得到唯一整体共轭，证明同一条原库曲线上的所有匹配投影由同一元在全塔上校正。固定弱标记时投影唯一。精确的首次返回稳定性另有必要条件，原库 Tied 不足以推出它。

## 覆盖、连通分支与所有有限层

[定理 C1–C4](CoverComparison.zh.md) 用单向不动点检验恢复整个 Galois 投影，消去单位连通分支的核假设，分类全部有限扩域及嵌入，并给出从逐层首次返回到同时返回的双向定理。直接适用于任意原库 Base。

## 分歧处的测度及除子

[定理 M1–M4](Measured.zh.md) 从原库的交叉测度重建可测标记，确定其分布以及给定标记的条件核。分歧处的迹计算使用剩余嵌入。对原始点的单行概率给出统一界，对独立标记给出单向除子判据。

## 周期几何点与实际覆盖塔

[定理 G1–G4](GeometricPoints.zh.md) 直接处理原库的周期几何点及完备化。适用对象、每一处的量词、无穷位的非平凡性、拓扑与集合层的区别均在该页说明。

## 过滤、接触测度和原始交叉行

[定理 R1–R4](Ramification.zh.md) 给出完整的局部商公式、两个塔的拓扑和测度唯一性，并从原库的整元图求值恢复原始行的完整稳定子。

## 特征标和图高度

[定理 C1–C4](Characters.zh.md) 分别处理绝对覆盖的标记、最终参数接口和域变换。[定理 S1–S4](ScalarHeights.zh.md) 从原始 Mx 作用的图高度给出重选代表和模型实现后仍有效的判别。

## 闭扩张、算术图和群同构

[G1–G5](ClosedExtensions.zh.md) 分别标明同一基底、受支持的原始实例和环境自同态三种不同范围。[L1–L4](GlobalLabels.zh.md) 区分直接导入的中心同源定义、尚须实例化的存在结果和逐数域的自守前提。

## 首次返回判据与固定 Weil 投影

[独立标记](IndependentTests.zh.md) 从算术矩阵系统经过绝对覆盖和紧性下降，对全部素数同时恢复首次返回。标量判据允许变更每一次的辅助系统和搬移。在 [FixedWeil](FixedWeil.zh.md) 中，秩一测试的条件不引用比较同构。充分性仍需可先比较有理层，完整的单域唯一性在这里限于有理数域。

公开入口依次为 [independent_fields](Gaussian/IndependentFields.lean)、[scalar_fit_iff](Gaussian/ScalarFit.lean)、[absolute_separation](Gaussian/AbsoluteSeparation.lean)、[inner_iff](Gaussian/WeilRigidity.lean)、[projection_iff](Gaussian/WeilProjection.lean)、[tied_comparison](Gaussian/WeilAllFields.lean)、[mixed_comparison](Gaussian/WeilMixedComparison.lean)。

## 从一个模型和单个数域出发

[单域延拓](SingleField.zh.md) 分析任意给定数域上的同构及延拓的歧义，包含 [single_field_unique](Gaussian/SingleField.lean)、[simultaneous_iff](Gaussian/SimultaneousExtension.lean)。[单边重建](OneModel.zh.md) 从 [inherit_all](Gaussian/InheritDensity.lean) 到 [compare_prescribed](Gaussian/PrescribedCriterion.lean) 说明如何避免预设另一侧的紧特征性质、稠密性及分支条件。请分别核对两套接口的假设。

## 原生群、有限位与中心时间

[原生比较](NativeComparison.zh.md) 给出 [compare_finite](Gaussian/NativeIntrinsic.lean) 的精确条件、由密度得到的剩余域下降和紧性步骤。固定 Weil 商上的同构保持中心时间直线，见 [over_time](Gaussian/NativeClock.lean)。四个节选模块在本地生成，核对方法见 [验证记录](Verification.md)。

## 具体凝聚范畴比较

[范畴分离定理](CategorySeparation.zh.md) 直接使用 GaussianFoundations.Converse.Obj，求出分次秩和一个内在的正秩检验，排除一整类张量相容的等价。ATC 相对闭包的输入仍需在论文一侧核对。
