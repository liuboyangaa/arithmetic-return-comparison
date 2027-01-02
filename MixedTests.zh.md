# 用有限元组检验整个朗兰兹群

对两个给定模型，在每个闭单生成 Galois 子群上的比较并没有说明不同子群的元素能一起相乘。[本轮定理](Gaussian/TraceInclusion.lean) 给出一个等价于全群比较的检验。输入只涉及**一边有限元组在另一边能否同时逼近**。允许每次使用不同的目标元组，在不同精度、不同元组和不同标签集之间不预设相容性。

## 比较对象与范围

取两个 gln 的 Langlands 对象 $L,M$，用 $Z_L,Z_M$ 表示其群。固定 $\mathbf Q$ 上的 Foundations、两侧的 [FiniteLaws](Gaussian/NativeFinite.lean)、Shape、任意各自的分解 $s,t$，以及一个共同的 IsWeil 候选群 $W$ 和两侧指定的 IsQuotient 投影 $\phi,\psi$。分解存在性包含在 Shape 中。这里和 [原生输入说明](NativeComparison.zh.md) 的区别是**无需分离条件**。没有假设 Tate 提升、任何比较映射或给定的同源同构。

写 $\chi_L(P,x)$ 为 gln 的有理域原生特征函数，其中 $P$ 遍历有理域等重自守标签。结论中的合格同构 $e$ 按 [Compatible](Gaussian/NativeCompatible.lean) 定义。它是拓扑群同构，满足 $\psi e=\phi$，保持 Galois 投影、时间和所有有理域标签。对每个满足 Unramified 且两侧具有 FiniteLaws 的数域，同一个 $e$ 保持其所有嵌入的全部标签。这一结论未要求指定的局部映射相等。

### 等价定理

在以上假设下，下列四项等价。

1. 存在合格同构。
2. 任取有限集 $I$，元组 $x\in Z_L^I$，有限个有理标签 $D$ 和 $\varepsilon>0$，都存在 $y\in Z_M^I$，使对所有 $P\in D$ 和 $i,j,k\in I$ 同时有
   $$
   \big|\chi_L(P,x_i x_j x_k^{-1})-\chi_M(P,y_i y_j y_k^{-1})\big|<\varepsilon .
   $$
   允许指标重复。见 [TraceInclusion 与 trace_iff](Gaussian/TraceInclusion.lean) 及 [Inclusion](Gaussian/MixedInclusion.lean)。
3. 存在一个抽象群同态 $w:Z_L\to Z_M$，对所有 $P,z$ 满足 $\chi_M(P,wz)=\chi_L(P,z)$。不要求连续、双射或与投影交换。见 [abstract_iff](Gaussian/MixedCriterion.lean)。结论为合格同构的**存在性**，不保证给定的 $w$ 就是该同构。
4. 两个紧因子上的稀疏 Frobenius 检验成立，精确定义见下。

第二项只用群乘法和原生有理标签。时间坐标、Weil 投影、局部映射、Frobenius 代表都没有出现在这一项中。因此在上述输入有效的范围内，更换任意这些辅助选择后，合格同构的**存在性**相同。这里的内蕴性指带有理标签的群，未证明忘掉标签以后仍有相同的判别力。

[TraceGap](Gaussian/TraceGap.lean) 给出精确的否定形式。没有任何合格同构，当且仅当存在固定的有限 $I,x,D$ 和一个 $\varepsilon>0$，使**每一个**目标元组至少有一项误差达到 $\varepsilon$。坏的标签和三元组可依赖目标元组。源和目标对调后，存在上述差距的判定也不变。这个证据含有对所有目标元组的量词，不能只检查若干候选配对后就宣称已找到它。这里没有断言这项检验可计算，也没有给出两套原文之间的实际差距。

## 用不同素数的元组做检验

令 $A,B$ 为两个紧因子。采用 [Clock](Gaussian/Clock.lean) 的符号，Frobenius 是局部次数为 $-1$ 的提升在紧因子中的共轭类，保留该定义的全部选择。一个 [Probe](Gaussian/MixedProbes.lean) 由两个酉表示特征标 $p:A\to\mathbf C$、$q:B\to\mathbf C$ 组成，要求除有限多个素数外，在每个同一素数的两侧所有提升上，所有非负整数次幂的迹都相同。坏素数集允许依赖探针。这里的配对规则只看单素数。

[稀疏检验](Gaussian/MixedTests.lean) 的量词顺序如下。给定有限指标集、有限个探针、正容差和任意有限目标禁用素数集，存在有限的源禁用素数集，使得对源禁用集外任意由两两不同素数给出的 Frobenius 元组 $x$，都可以在目标禁用集外取一个同样由两两不同素数给出的元组 $y$。对整个元组和指定的全部探针，要求
$$
 |p(x_i x_j x_k^{-1})-q(y_i y_j y_k^{-1})|\le\varepsilon
$$
同时成立。**配对探针**时两边用同一素数，**测试元组**时两边的素数可以不同。没有要求预先选取一个跨素数的统一共轭元。任意有限个实际参数的检验只涉及有限个不等式，探针资格本身仍然是余有限条件。

## 证明路线

### 由有理标签取得稀疏检验

[一对探针来自同一个有理标签](Gaussian/MixedRational.lean)。先把幂迹相同变成所有有理试验读数的芽相同。将特征标拉回各自的有理域子群，在源侧用原生双射选标签，再将同一标签在目标侧实现。由原生局部公式与试验单射性，它正是目标侧原探针。于是给定有限个探针只要取有限个标签即可。在源侧用时间零截面，在目标侧用紧投影，原生不等式就给出紧因子上的不等式。这里利用两个映射都保乘法。

[元组稠密性](Gaussian/TupleDensity.lean) 将形状公理给出的单点稠密性加强为避开任意有限集的不同素数取样。在一边逐坐标选素数时，只须多排除已经选的有限个素数。先用严格不等式在整个紧群中找到目标元组，再在其开邻域中取样，就得到稀疏检验。若输入为第三项的抽象同态，取源时间零截面、给定同态和目标紧投影的复合也得到检验。合格同构显然给出第二、第三项。

### 从稀疏检验重建连续单射

固定有限元组长度、探针集和容差。满足弱不等式的元组对形成闭集，目标紧性使其到源元组的投影闭。由稠密性，这个投影包含所有源元组。然后在紧空间 $B^A$ 中同时放入所有三元组、探针和正误差约束。任意有限约束只用有限个源点及有限个探针，取最小容差即可。由有限交性质得到一个函数 $w:A\to B$，对全部三元组和探针有精确相等。见 [闭投影](Gaussian/MixedTests.lean)、[有限交](Gaussian/MixedErrors.lean) 与 [精确解](Gaussian/MixedCompact.lean)。

由两侧表相等，所有酉特征标都可配对，且能在各侧分辨单位元。取三个相同指标得到 $p(a)=q(w(a))$。再取 $a,b,ab$ 得到 $w(a)w(b)w(ab)^{-1}=1$。这就解释了三元乘积以及允许指标重复的原因。分辨单位元还给出单射。全部特征标的联合取值映射在单位元值的纤维中只有单位元。把目标单位元的开邻域补集投到取值空间，所得紧集闭且避开该值，故 $w$ 在单位元连续。见 [MixedHom](Gaussian/MixedHom.lean)。

### 无须预先对齐 Galois 商

把有理 Galois 群的特征标拉回两个紧因子，得到配对探针。它们首先只说明 $\gamma(a)$ 与 $\delta(w(a))$ 逐点共轭。以下独立的 [同时共轭定理](Gaussian/RationalRigidity.lean) 消除了共轭元对 $a$ 的依赖。

设 $f,g:H\to G_{\mathbf Q}$ 是抽象同态，$f$ 满射，且 $f(x),g(x)$ 对每个 $x$ 共轭。则存在单个 $y$ 使 $g=\operatorname{Ad}(y)f$。这里 $H$ 任意，无需同态连续。证明只使用 gln 的 [Wreath 条件](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/LanglandsGroupUniqueness/Steps.lean#L28-L29)、[Kummer 构造](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/LanglandsGroupUniqueness/Kummer.lean) 和 [余圈公式](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/LanglandsGroupUniqueness/WreathProductKernel.lean#L26-L33)。

1. 固定开正规子群 $V$，记商为 $Q$。取模 5 的正则置换模余圈 $c$，其在 $V$ 上满射。在 $V$ 上，$c$ 对乘法可加，共轭作用则变为左平移。取 $x\in H$ 使 $f(x)\in V$ 且 $c(f(x))$ 是单位位置的点质量。取 $y$ 使 $g(x)=yf(x)y^{-1}$。
2. 给定 $z$，对字 $x^2 z x z^{-1}$ 取一个共轭元 $t$。在 $Q$ 上它给出两份相同的权重函数，分别是
   $$
   2\delta_{\bar y}+\delta_{\overline{g(z)}\bar y},
   \qquad 2\delta_{\bar t}+\delta_{\bar t\overline{f(z)}} .
   $$
   在模 5 中能恢复两个有序位置，重合时权重是 3。于是 $\bar t=\bar y$，从而 $g(z)\equiv y f(z)y^{-1}\pmod V$。这里 $y$ 对该商的所有 $z$ 有效。见 [恢复位置](Gaussian/WreathCode.lean) 和 [有限商定理](Gaussian/WreathConjugacy.lean)。
3. 同时满足一个商上所有等式的共轭元集闭、非空。用开正规子群的交处理有限个商，再由紧性得到 [所有商上的同一个共轭元](Gaussian/WreathRigidity.lean)。

将这个共轭元提升到 $B$，在目标侧校正 $w$，全部探针等式保持不变。此后 $\delta w=\gamma$。

### 为何单向检验已经保证满射

设 $K_A=\ker\gamma$，$K_B=\ker\delta$。gln 的 Same 中的 aligned 只在这些核上给出同构 $b$，且配对探针的值在其图上相同。这里的 [on_kernel](Gaussian/MixedAlignment.lean) 没有取得整个群的同构。令 $u=(w|_{K_A})b^{-1}$，它是 $K_B$ 的连续自同态，并保持全部目标探针 $q$ 的值。

给定 $x\in K_B$，取 $u^{n_i}x$ 的收敛子列。相邻项的商趋于单位元。令 $R$ 为全部 $q$ 的联合取值，利用 $Ru=R$ 得
$$
 R\big(u^{n_{i+1}-n_i}(x)x^{-1}\big)
 =
 R\big(u^{n_{i+1}}(x)(u^{n_i}(x))^{-1}\big)
 \longrightarrow R(1).
$$
左侧都属于紧闭集 $R(u(K_B)x^{-1})$。由于 $R$ 分辨单位元，$x\in u(K_B)$。由此得到核上满射，再用公共 Galois 商得整个群上的满射。见 [递归与紧性](Gaussian/MixedSurjection.lean)、[从核到全群](Gaussian/MixedKernels.lean) 及 [紧群同构](Gaussian/MixedEquivalence.lean)。

### 恢复指定投影与标签

紧因子的同构保留探针值，对所有幂应用这个等式得到 gln 的 Rel。由 Same 的类条件得到 [Keeps](Gaussian/MixedPreserves.lean)，进而得到原生有理测试。再沿固定数域塔作 Weil 校正，用全部一维扭曲恢复各域标签。见 [mixed_global](Gaussian/MixedGlobal.lean) 和 [mixed_iff](Gaussian/MixedCriterion.lean)。校正可能改变最初的映射，不能据此断定它仍满足另行指定的局部等式。

## 反向审查及应用边界

* 素数元组只需满足近似等式。取极限后才使用含有 $ab$ 的特殊元组。未假定素数稠密集本身对乘法封闭。
* 没有从紧群的连续单射直接推出满射，也没有假设所有逐点共轭自动由同一个元素实现。上面两项分别使用核上的同构以及有理 Galois 群的特殊性质。
* 若另有分离条件，则 [早先的比较](Gaussian/NativeIntrinsic.lean) 直接给出通过检验的证明。OpenAI [第 X 篇关于 Weil 核的推论](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L742-L766) 针对该文的同时标记曲线。要在这里使用它，仍须把那里的群、标记、局部公式和投影落实到 gln 的相应输入，并校验余下的简单群条件。
* [第 X 篇的局部定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L283-L318) 区分无穷位、有限位的单个 Weil 元素与整个惯性群。本轮全群判据没有解决指定局部映射的同时共轭。也没有把两篇原文的完整几何等价约化成这个群判据。

## 保持额外的图

[同时判据](JointDiagrams.zh.md) 将目标值限制在同一个紧参数控制的族内，覆盖全部有限处与实处映射。
