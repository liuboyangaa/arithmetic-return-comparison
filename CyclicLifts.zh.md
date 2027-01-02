# 同一商群比较在所有闭单生成子群上的提升

## 结论

取 [最大分离商](Reduction.zh.md) 的同一组原生输入。以下各条只需要有理域的 Foundations、两侧有理域的 FiniteLaws、各自的 Shape、一个共同的 Weil 候选群 $W$ 及 IsWeil、两个满足 IsQuotient 的指定投影 $\phi:L\to W$、$\psi:M\to W$。分解可从 Shape 中取出，不要求两侧使用相关的选择。记原始 Galois 投影为 $\gamma_L,\gamma_M$，记内蕴商映射为 $q_L:L\to\bar L,\ q_M:M\to\bar M$。这些投影和群均取 gln 的原生类型。

称 $\bar L\to\bar M$ 的拓扑群同构 $e$ **通过有理测试**，若它满足下列要求。

* 在指定的 $W$ 上逐点相等。
* 只要右侧有理域的某个原生标签在 $N_\psi$ 上恒取其单位元值，就对所有 $e q_L(x)=q_M(y)$ 的代表有 $\chi_L(P,x)=\chi_M(P,y)$。

[Checked 和 Full](Gaussian/QuotientTests.lean) 及 [test_iff](Gaussian/QuotientFull.lean) 证明，以上两个要求等价于在 $W$ 上相等且满足整个 [Catalogue](Gaussian/UniversalCatalogue.lean)。存在这样的同构，所有这样的同构构成 $\ker\psi$ 在目标侧共轭的一个轨道。这里不主张共轭元唯一。

**原群提升定理。** 任取一个通过有理测试的 $e$。对每个绝对 Galois 元素 $\sigma$，记 $U_\sigma=\overline{\langle\sigma\rangle}$。存在一个拓扑群同构 $b:\ker\gamma_L\to\ker\gamma_M$，使得对每个 $\sigma$ 都存在拓扑群同构
$$
 f_\sigma:\gamma_L^{-1}(U_\sigma)\longrightarrow \gamma_M^{-1}(U_\sigma)
$$
同时具有以下性质。

1. $f_\sigma$ 在 $\ker\gamma_L$ 上等于 $b$。Shape 识别这个核为单位连通分支。
2. $\gamma_M f_\sigma=\gamma_L$，$\psi f_\sigma=\phi$，$q_M f_\sigma=e q_L$。所有等式均为逐点等式。
3. 对任意数域 $E$，只要该域有 Unramified 和两侧 FiniteLaws，就对每个嵌入 $i:E\to\overline{\mathbb Q}$、每个原生等重参数 $P$ 以及逆像中的每个 $x$ 有
$$
 \chi_M(i,P,f_\sigma(x))=\chi_L(i,P,x).
$$
这里也包括**不要求下降的标签**。取 $E=\mathbb Q$ 时不需要新假设。所有域和标签共用上述同一族映射。

本版 Lean 验收覆盖了某个商同构的整族提升和逐点共轭公式。将两者与单轨道结论合并到上面的全称表述，这一步在下文作书面推导。见 [lifts 和 conjugate_lift](Gaussian/CyclicLifts.lean) 以及 [Family 的精确量词](Gaussian/CyclicFamily.lean)。在 $W$ 上相等还说明这族映射在 $\ker\phi$ 上限制为同一个到 $\ker\psi$ 的同构。给定一个闭单生成子群，它的逆像中任意多的元素都可以同时比较，包括极限点。

**边界。** 如果 $\sigma,\tau$ 各自生成的闭子群有非平凡交，定理没有要求 $f_\sigma$ 和 $f_\tau$ 在整个交的逆像上一致。即便有这样的相容性，还须检验不在同一闭单生成子群中的两个元素的乘法。有限位的完整分解群一般不能当成闭单生成群。定理没有给出所有指定局部嵌入的逐点相等，也没有证明未取商的两个全群不等价。

## 商上唯一性与同时选取

[QuotientOver](Gaussian/QuotientOver.lean) 通过原群到具体商的满射将连通核、交换子闭包条件和适当映射性质传下去，从而重新导出 Hilbert 条件。[QuotientSeparated](Gaussian/QuotientSeparated.lean) 使用最大商的分离性。[QuotientCentered](Gaussian/QuotientCentered.lean) 将商上紧因子的试验拉回原群，经原生参数双射取得标签。该标签自动下降，因为这些表示是沿投影拉回的。因此有理测试已经足以对目标上的差自同构逐个检测共轭类。

[QuotientInner](Gaussian/QuotientInner.lean) 在任一有相应有限律的数域上应用单域内自同构定理，得到一个导群元素。将其提回原群，投影等式保证提升落在原 Weil 核中。取有理域得到 [kernel_orbit](Gaussian/QuotientOrbit.lean)，进而得商群上的单轨道。反方向使用原生 Bijection 中的共轭变换律。

原群 Weil 核紧，所以商群上的比较映射集合在点态收敛拓扑下紧。对任意族闭条件，存在同时满足全部条件的合格比较，当且仅当每个有限子族都能由一个合格比较同时满足。[diagrams](Gaussian/QuotientDiagrams.lean) 还允许每个图表带一个独立的紧参数，但一个图表中所有点必须使用同一个参数。这一结论允许不可数指标族。它不把每一项单独可解偷换成每个有限子族联合可解。

## 为什么能提回原群

写两个群为时间因子与紧群 $G,H$ 的直积。这里的 $N_G,N_H$ 表示紧群内的 CentralIsogenyKernel。以下分三步完成。

### 第一步 · 在同源比较中保留子群

从有理特征表按 gln 的 Same 定理取一个强对应 $S\subset G\times H$ 和单位连通分支同构的图 $\Phi\subset S$。强对应闭、双向满、保持 Galois 像、在 Galois 像相同的双边共轭下稳定，而且同一源元素的任意两个对应值在目标单位分支下共轭。其上的每一对满足紧特征标的 Frobenius 比较关系 Rel。单有 Rel 不足以在下文直接使用这些强对应的额外性质。

[gln 的同源证明](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/LanglandsGroupIsogeny/Isogeny.lean#L85-L109) 依次在阿贝尔部分和中心部分作切割。沿用这些已证引理，[joint_adapted](Gaussian/CyclicIsogeny.lean) 保留下来的子群 $Q$ 包含 $\Phi$ 与 $N_G\times1$，且满射到第一因子。对任意 $p\in Q$，存在 $a\in N_G$ 使得由 $(a,1)p$ 和 $\Phi$ 生成的子群整个包含于 $S$。这来自 Upto 中的 Sig 条件。

[闭包论证](Gaussian/CyclicKernel.lean) 说明对 $p\in\overline Q$，至少还能选取 $a\in N_G$ 使 $S(ap_1,p_2)$。这里使用紧性。若 $p_1=1$，由 $S$ 的纤维共轭性，$p_2$ 与 $\Phi(a)$ 共轭。原文的 [平坦核识别](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/LanglandsGroupIsogeny/FlatSubgroup.lean#L49-L63) 将 $N_G$ 送到 $N_H$，所以 $p_2\in N_H$。一般情形先核对 Galois 像，再消去 $\Phi$ 中一对元素，化为上面的情形，得到
$$
 p_1\in N_G\ \Longleftrightarrow\ p_2\in N_H.
$$
通过图 $\Phi$ 补足目标的单位分支，两侧投影都满。由紧群的 Goursat 引理得到一个商同构，其图包含 $\overline Q$ 在商中的像。见 [CyclicClosure](Gaussian/CyclicClosure.lean) 与 [CyclicPieces](Gaussian/CyclicPieces.lean)。

对任一 $x\in G$ 取 $p=(x,y)\in Q$，以上述 $(a,1)p$ 和 $\Phi$ 生成闭子群 $C$。它在 $S\cap\overline Q$ 中。由于 $a$ 在单位分支中，利用 $\Phi$ 可以把第一坐标从 $ax$ 改回 $x$。于是每个 $x$ 都被这种子群覆盖。这里没有断言各个 $C$ 的并为子群。

### 第二步 · 闭单生成群的整个逆像

对给定的 $\sigma$，用 Galois 满射选取 $x$，使它的 Galois 像为 $\sigma$。覆盖 $x$ 的 $C$ 的 Galois 像紧，包含 $U_\sigma$。两个投影上的原像仍可能有许多提升，但 $\Phi\subset C$ 可以补齐每一整个纤维。将 $C$ 限制到两边的 $U_\sigma$ 逆像后，两个投影分别为满射。强对应将单位元只与单位元配对，所以两个投影的核都平凡。由 [graph_on](Gaussian/CyclicGraph.lean) 得到真正的紧群同构。所有这些同构在单位分支上的图都是 $\Phi$。

### 第三步 · 同一个 Weil 校正

将 $S$ 与 $\overline Q$ 的信息同时用于 [适配性证明](Gaussian/CyclicAdapted.lean)。在商上用余终数域塔校正 Weil 作用，所得共轭元的 Galois 像平凡。因此它能提升到原紧群的单位分支。用同一个提升预合成每个闭单生成子群上的比较以及单位分支同构。这种校正保留 $S$，见 [CyclicAdjust](Gaussian/CyclicAdjust.lean) 和 [CyclicWeil](Gaussian/CyclicWeil.lean)。再逐点接回实时间直线，得到 [原群上的代表](Gaussian/CyclicRepresentatives.lean)。投影等式确保原群的 Weil 映射被严格保持。

以上得到一个商同构和它的提升族。对任意另一个通过有理测试的商同构，用前面已证的单轨道结论，以一个原群 Weil 核元素在目标侧同时校正整族，由此得到全称量词。

## 不能下降的标签如何比较

不能只从商群同构读取原群特征标。我们保留了强对应 $S$，在补回时间后用 $x\sim y$ 表示时间相等且紧分量属于这个对应。

**有理域。** 先将任意有理域的正特征标按维数归纳分解为加法原子。对维数 $n>0$ 的原子表示 $\rho$，时间直线中心，故 $\rho(t/n)=cI$。于是
$$
 \rho(t)=\det(\rho(t/n))I .
$$
时间部分由这一维特征标给出，余下部分完全从紧群拉回。时间部分由有理素数试验的共同时间读数确定。紧部分由表相等、Rel 和试验单射性确定。合并后，所有余有限测试相合的有理域酉特征标在 $x\sim y$ 上都相等。见 [CyclicTime](Gaussian/CyclicTime.lean)、[CyclicValues](Gaussian/CyclicValues.lean) 与 [at_link](Gaussian/CyclicTotals.lean)。

**一般数域。** 固定一个可用的 $E,i,P$。将固定子群上的两侧标签延零为 $u,v$。先乘上从固定 Galois 子群拉回的一维特征标，再对全体陪集做诱导。陪集按 Galois 商一一对应，代表可选为两侧 Galois 像相等。即便这不是默认代表，乘积在固定子群内共轭不变，故诱导和不变。[CyclicWeights](Gaussian/CyclicWeights.lean) 和 [CyclicSums](Gaussian/CyclicSums.lean) 证明，余有限有理素数处的全部分支有相同矩，因而诱导和的有理测试一致。由上一步，所有这些加权和在整个 $\sim$ 上都相等。

要恢复原始标签，还须将这些等式转回一边。定义 $g(x)=v(y)$，其中 $x\sim y$。这不依赖 $y$，因为两个选择相差目标的 Galois 核中的共轭。函数 $g$ 连续，因为紧对应到源紧群的投影是满的适当映射，乘上时间直线仍为商映射。见 [CyclicPullback](Gaussian/CyclicPullback.lean)。没有假设存在连续的逐点选取。强对应在配对共轭下的稳定性使 $g$ 的加权诱导和在 $x$ 处等于 $v$ 的相应和在 $y$ 处。对 $u-g$ 应用全部一维扭曲的检测定理，就得到 $u(x)=g(x)$。见 [CyclicDetection](Gaussian/CyclicDetection.lean) 与 [CyclicNative](Gaussian/CyclicNative.lean)。

## 反向审查与来源

* 商群上代表任取仍能读取标签，当且仅当它下降。提升定理选出的原群配对多了一条强对应约束，所以能保留更多标签。二者相容。
* 只用不同数域各自的同构，不能推出上述共同限制。证明中的 $\Phi$、强对应和最后的两个共轭校正都是统一选取的。按 $\sigma$ 改变的是包含 $\Phi$ 的闭子群。
* [ATC X 的比较目标](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L281-L318) 还讨论指定局部映射在单个 Weil 元素与整个 Deligne 群上的共轭、分歧处的惯性以及有限个因子上的同时共轭。本节没有将 Galois 逆像的比较等同于这些局部结论。[X 中的固定 Weil 商](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L406-L430) 解释了为何这里坚持投影逐点相等。要实际应用于两份来源，仍须构造使 ATC 文本满足本节各项原生 Lean 输入的翻译。

## 全群检验

[有限元组判据](MixedTests.zh.md) 直接检验全群乘法。它没有假定本页构造的提升族互相拼接。
