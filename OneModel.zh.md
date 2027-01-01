# 单边条件能推出哪些全局比较

两个接口的名字容易混淆。本文用 $D$ 表示 gln 的 `LocalLanglandsTheory.Datum`，用 $L$ 表示 `GeneralLinearForms.MainStatements₂.Langlands`。从 $L$ 可按 [WeilOriginal](Gaussian/WeilOriginal.lean) 和 [原始坐标](Gaussian/RealizeDatum.lean) 所用的构造取得一个 $D_L$。这里的定理仍要求验证 $D_L$ 上的相应自守对应。构造出群及局部映射本身并未验证这条要求。

## 先把结论中的投影固定

固定 $W$、目标模型 $L$、投影 $p':Z_L\to W$。假设 $W$ 满足 `IsWeil`，$p'$ 满足 `IsQuotient`。给 $D,D_L$ 分别指定正规化的钟 $S,P$，写为 $Z=\mathbf R\times A$ 和 $Z_L=\mathbf R\times B$。这里两个紧群都可度量，钟还要求有限处的模与 Galois 映射相容。两侧都满足对应的 `Datum.IsLanglands`。进一步要求

* $B\to G_{\mathbf Q}$ 满射、核连通，且目标的 Frobenius 共轭类与每个非空开集在无穷多个素数处相交。
* $D_B=\overline{[B^0,B^0]}$ 可由连续满射到模中心后为非交换拓扑单群的群分离点。由 [分离判据](Gaussian/SeparationCriterion.lean)，这恰好等价于 gln 的中心同源核平凡。特别地，提升性质或具有这种因子的直积表示分别给出充分条件。此处没有假设 $A$ 与 $B$ 已有共同表示表或某个同构。
* gln 的数论条件 `St_weil`。它用于由 Weil 商推出紧群上无穷型的性质，[WeilTypes](Gaussian/WeilTypes.lean) 给出该推导。

对一个与 Galois 投影相容的给定连续同态 $p:Z\to W$，[compare_prescribed](Gaussian/PrescribedCriterion.lean) 证明以下两项等价。

1. 对固定共尾塔中任意远处的某些层，任给该层的连续幺正 idèle 类特征，除有限多个有限处外，在该处所有规定的测试上，两边经各自投影和 Artin 映射得到的特征值相等。量词见 [RankOne](Gaussian/WeilRankOne.lean)。例外集可依赖层和特征。
2. 存在紧群拓扑同构 $w:A\to B$。保持实时间、在紧因子上用 $w$ 得到的 $f:Z\to Z_L$ 满足 $p'f=p$，并具有 [Canonical](Gaussian/CanonicalComparison.lean) 的全部性质。同时 $p$ 满足 [QuotientFacts](Gaussian/DerivedProjection.lean)。

后者包括 $p$ 满、固有、时间由 idèle 模决定，以及核的两个等式

$$
\ker p=\{0\}\times\overline{[A^0,A^0]}
=\bigcap_i\overline{[H_i,H_i]},
$$

其中 $H_i$ 遍历各数域嵌入对应的开子群。Lean 把实加法群写成乘法记号。这里的标签比较是所有数域上 `Attached` 的双向保持，包含[给定单域同构的延拓与轨道](SingleField.zh.md)。仅比较一个素数的迹不够推出投影相等。

## 容易混为一谈的三个版本

| 输入 | 能得到的结论 |
|---|---|
| 只给目标的 $p'$ | [calibrated](Gaussian/Calibrated.lean) 构造 $f$，再取 $p=p'f$。这一行没有解决预定源投影的问题。 |
| 给源侧 [FiniteTied](Gaussian/WeilFiniteTied.lean) | [mixed_with_kernel](Gaussian/MixedWithKernel.lean) 保持相应的源投影，并推出全部商性质。有限处条件包括对每个素数和每个所指定的提升存在局部映射，依然是实质假设。 |
| 两个预先给定的原始 Weil 商 | [from_original](Gaussian/PrescribedCriterion.lean) 用源群第二可数性及其分裂构造钟，对原给出的两个投影得到精确等式。仍要验证两套 `Datum.IsLanglands`。 |

## 单边输入怎样传到另一边

1. 按有理层测试构造正特征的匹配。行列式和时间方向的幂关系让目标上的紧特征有限阶性质传回源侧。不可约表示限制在中心时间上为标量，行列式的有限阶与实群可除性迫使该标量平凡。由此得到[紧特征表相等](Gaussian/AutomaticTables.lean)。
2. [InheritDensity](Gaussian/InheritDensity.lean) 将源侧的开集化为共轭不变的连续函数测试。用特征和逼近，比较归一化 Haar 均值，再用目标的稠密性得到所需的源侧素数。这里没有把特征的一一对应直接解释成群同构。
3. [InheritComponents](Gaussian/InheritComponents.lean) 对共轭类的闭关系检查 Galois 投影与连通性。[WeilHilbert](Gaussian/WeilHilbert.lean) 与无穷型的论证给出紧群比较所需的其余算术输入。中心同源核平凡才允许从商的同构提升。
4. [OneSideExact](Gaussian/OneSideExact.lean) 用共尾塔的秩一测试同时校正投影。反向证明将全部层的标签等式应用于秩一特征。[MixedWithKernel](Gaussian/MixedWithKernel.lean) 再由确切的投影等式传递商性质。

## 范围与待核查之处

上述定理没有从 ATC 的书面公理抽取一个满足此 Lean 接口的模型。尤其必须区分全局标签相等、每个局部同态分别共轭、全部同态共用一个共轭元。这些结论有不同的量词。即使前者成立，也没有直接得到底层几何或其修改、交理论的等价。
