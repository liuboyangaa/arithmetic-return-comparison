# 固定 Weil 投影的比较

## 结论和来源边界

给定两个朗兰兹数据，预先固定它们到同一个 $W$ 的投影。能否让保持自守标签的同构还满足投影**逐点相等**？这一问题比只有 Galois 投影相同更强。这里得到秩一充要判据，并对两种不同的有限素位接口给出实现。最后证明有理数域上的唯一性。

| 结论 | 关键输入 | Lean 入口 |
| --- | --- | --- |
| 同一群到 $W$ 的两个映射只差一次共轭 | Galois 相同、共尾层 Artin 相同 | [inner_iff](Gaussian/WeilRigidity.lean) |
| 保持有理层附着且在固定 $W$ 上的同构存在的充要判据 | 可先比较有理层、共尾层秩一读数、下列基本条件 | [projection_iff](Gaussian/WeilProjection.lean) |
| 一边只给首次局部支撑，另一边给 `AtPrime` | 另需原始自守律、紧分解、中心同源和目标分离性 | [mixed_comparison](Gaussian/WeilMixedComparison.lean) |
| 双方都给有限处互反公式 | 同样的全局条件 | [tied_comparison](Gaussian/WeilAllFields.lean) |
| 有理层所有第二张同构的精确分类 | 同一 $W$、中心化不可约表示的标记、下文的结构条件 | [orbit 与 automatic](Gaussian/WeilOrbit.lean) |

[OpenAI 第 X 篇的全局定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L181-L216) 在两条 simultaneous marked arithmetic tensor curves 上陈述。这里的形式输入为 Gaussian 代码中的 `LocalLanglandsTheory.Datum`、`Candidate.IsWeil` 等。把一条 Tensor 曲线的全部数据装入这些定义，还需兑现文末的输入表。没有使用两套原始几何已经等价的假设。

## 一、映射的刚性

对任意群 $Z$ 及两个同态 $\alpha,\beta:Z\to W$，记 $\pi:W\to\Gamma_{\mathbf Q}$ 为 Galois 投影。对嵌入 $i:F\hookrightarrow\overline{\mathbf Q}$，用 $W_i$ 表示固定 $i(F)$ 的原像，用 $A_i:W_i\to C_F$ 表示给定 Artin 映射。`Agrees` 要求对所有 $\alpha(z)\in W_i$ 有 $A_i(\beta(z))=A_i(\alpha(z))$。先固定 $\pi\alpha=\pi\beta$，因而两边都在 $W_i$ 中。

沿原文穷尽 $\overline{\mathbf Q}$ 的递增有限 Galois 塔 $F_n$，有
$$
\left(\exists^\infty n,\ \mathrm{Agrees}_{F_n}\right)
\ \Longleftrightarrow\
\exists u\in\ker\pi,\ \forall z,\quad\beta(z)=u\alpha(z)u^{-1}.
$$
$\exists^\infty$ 在此精确表示每个下界以上都有满足条件的层。反向实际上给出所有数域的结论。这里不要求 $Z$ 紧、不要求同态满、不必给出相容的逐层共轭元。

### 为什么差异余循环能消去

1. 由 `IsWeil` 的换标、转移与交换化条件，在 $F/E$ 有限 Galois 时推出 [Galois 乘积公式](Gaussian/WeilNorm.lean)。$C_E\to C_F$ 单射来自归一化迹对角线计算。固定类下降时，先把代表在 Galois 作用下的比值写成主 idèle，再用域的乘法 Hilbert 90 改代表，最后对固定 idèle 下降。见 [单射](Gaussian/IdeleFixed.lean) 与 [固定类](Gaussian/ClassDescent.lean)。这里的域版本不能直接替代 idèle **类群**版本。

2. 对循环扩张，取生成元 $\tau$。余循环在 $\tau$ 的值的共轭乘积为一。把该值提升到 $W_F$，借上一步和单射知它在 $W_E$ 上的 Artin 值平凡。因此它落在 $W_E$ 的闭交换子群中。在 $W_F$ 上将 $A_F$ 再模去 $x/\tau x$ 的像，所有这些交换子都消失。该像闭，因为可先消去实数方向再用范数一部分的紧性。见 [交换子计算](Gaussian/WeilCyclic.lean) 和 [循环情形](Gaussian/CyclicVanish.lean)。

3. 对有限 $p$ 群，取非平凡中心循环子群，先在其上消去余循环，再用固定类下降和群阶归纳。对一般有限群，把余循环限制到 Sylow 子群。陪集乘积说明在该子群上平凡化后，原类的子群指数次幂为一。若原类的阶有素因子 $p$，则它必须整除相应 Sylow 指数，矛盾。无穷阶的约定 `orderOf = 0` 同样被该论证排除。见 [素数幂情形](Gaussian/IdelePrimary.lean)、[指数计算](Gaussian/IdeleIndex.lean) 和 [vanish](Gaussian/IdeleVanish.lean)。

4. 在一层上，$A_i(\beta(z)\alpha(z)^{-1})$ 是交叉同态。`Agrees` 使它通过有限 Galois 群中的实际像分解，不需要该像为全群。换到该像的固定域即可应用第三步。把消去差异的类归一化到范数一，提升后得到 [finite_solution](Gaussian/WeilSolution.lean)。

### 从有限层到同一个元素

层 $F$ 的解集由 $u\in W_F$ 以及对所有 $z$ 的误差落在 $\overline{[W_F,W_F]}$ 定义。它在 $W$ 中闭，且由交换子群的单调性向下相容。范数一的归一化提升的全部正整数次幂都在该层固定的紧集内，所以在有理层上的对数范数只能为零。由此所有解都可在**同一个有理层紧集**内寻找。任意有限组约束由足够高的一层同时满足。有限交性质给出全塔元素，穷尽性使其 Galois 投影为一，`IsWeil.limit` 清除所有剩余误差。见 [紧集](Gaussian/WeilBand.lean)、[闭条件](Gaussian/WeilClosed.lean)、[全塔](Gaussian/WeilTower.lean)。反向由 Artin 类在本群共轭下不变得到。

## 二、与候选比较映射无关的条件

令 $D,D'$ 为两个 `Datum`，群分别为 $Z,Z'$，$\phi,\phi'$ 为到 $W$ 的连续同态，诱导各自给定的 Galois 投影。对 $i:F\hookrightarrow\overline{\mathbf Q}$，`RankOne` 的精确含义是
$$
\forall\chi:C_F\to_{\rm cont}\mathrm U(1),\quad
\forall^{\rm cof}v,\quad \forall s\text{ 位于 }v,\quad
\chi A_i\phi(s_D)=\chi A_i\phi'(s_{D'}).
$$
其中 $s$ 是 [Test](Gaussian/ParameterTests.lean)，包含绝对素位、Galois 元素、负次数及 $\mathrm{SU}(2)$ 元素。两边各自选择把素位带到本边局部坐标的提升。有限例外集允许依赖 $\chi$ 和 $F$。这个条件没有出现 $Z\to Z'$ 的比较同构。

已给定 [有理比较](Gaussian/PullOnFields.lean) 时，在两边的域 $F$ 具有 `Correspondence` 的前提下，上式等价于沿该比较映射的 `Agrees`。因为每个 $\chi A_i$ 的拉回是连续的一维酉特征，分别使用 [扭曲诱导分离](Gaussian/AllFields.lean) 和 [矩阵拉回](Gaussian/PullOnFields.lean) 即得两个方向。连续酉特征分离 idèle 类。见 [rank_iff_agrees](Gaussian/WeilCriterion.lean)。

现在假设 $\phi$ 满，$D.\mathrm{gal}$ 开，双方满足有理层 `Laws`，且共尾多个塔层上两边都有 `Correspondence`。在这些条件下，以下两条等价。

* 存在拓扑群同构 $e$ 满足 $\phi'e=\phi$，并把每个有理层 `Attached` 关系沿拉回保留。一开始只要求单向蕴含。
* 存在一个有理比较，且在共尾多个**同时有两边对应律**的塔层上成立 `RankOne`。

正向用目标的 `aut` 和源的 `good` 导出有理迹读数，再应用上述必要性。反向取任意初始有理比较，得到第一节的 $u$，取 $g\in Z$ 使 $\phi(g)=u^{-1}$，将初始同构预合成 $\operatorname{Ad}(g)$。Galois 投影不变，迹不变，固定的 Weil 投影现在严格相同。见 [必要性](Gaussian/WeilNecessary.lean)、[校正](Gaussian/WeilNormalize.lean)、[充要判据](Gaussian/WeilProjection.lean)。

因此在上述相关域的输入成立时，若一个域上有一个连续特征的读数在无限多个素位出现差异，就能排除**全部**这类同构。单个坏素位或一张具体映射的失配不够。目前没有在两个原始对象之间发现这种差异。

## 三、从原始局部输入推出读数相容

### 路线 A　从两组有限互反公式出发

[原稿的 IsTied](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/WeilForm/Statement.lean#L24-L50) 使用底层子域 $k$。在 $k=\bot$ 处，域和陪域都是整个群的子类型。[FiniteTied](Gaussian/WeilFiniteTied.lean) 逐条保留整体连续性、Galois 投影和有限素位公式中需要的部分。精确地说，若原来的 `u` 满足 `h : IsTied D u`，保留 `h.cont`、`h.gal`。对 `h.fin p x` 给出的 $(\iota,b,t)$，保留 $(\iota,b.\mathrm{artin},t)$，丢弃局部连续性、局部 Galois 条件和无穷处条件。子群分别为 $(\operatorname{Gal} k).\mathrm{comap}(D.\mathrm{gal})$ 及同样的 Weil 原像。

这个投影步骤是逐字段的源文核查。导入的大型汇总文件会牵涉六万多额外模块，此处没有将其整棵依赖树纳入验证。实际导入了 `WW`、`Pt`、`weilReciprocityMap` 和原始 `Datum` 与 `Candidate`。`FiniteTied` 至本节结论的推导均在 Lean 中。没有假定两套局部同态彼此相等。

对原始测试 $s$，取其绝对素位 $P$ 上固定该数域的 Frobenius 提升 $\tau$。记 $q$ 为剩余域大小。次数 $-m$ 给出
$$
(\sigma x)^{q^m}\equiv x\pmod P .
$$
故 $\tau^{m+1}\sigma$ 也是 Frobenius 提升，从而 $\sigma$ 属于由所有提升生成的 `WW`。对底域重算次数可将同一个 $\sigma$ 放入底域的局部 Weil 群。[test_in_W](Gaussian/WeilTest.lean) 与 [bottom_test](Gaussian/WeilBottom.lean) 包含 $m=0$。代入有限互反公式，两边的 Artin 值的逆都等于同一个处的
$\operatorname{atPlace}_v(\operatorname{weilReciprocityMap}_v(\sigma))$。见 [tied_value](Gaussian/WeilObserved.lean)。这给出逐测试的相等，强于所需的余有限相等。

### 路线 B　两种局部定义混用

目标端有原始 `AtPrime` 条件，源端只要求 [Supported](Gaussian/WeilSupport.lean)。对给定数域，在余有限个被测试的 $v$，至少存在一个次数 $-1$ 的局部元素，使其 Artin 类的逆是一个来自 $F_v^\times$ 的单处类。没有规定对应局部单位或赋值，也没有指定目标端的提升。[tied_support](Gaussian/WeilSupport.lean) 将路线 A 的源端接入这一条件。

**赋值为什么被迫正确。** 设一个测试的次数是 $-m$，$q=p^f$，其 Artin 类的逆等于 $\operatorname{atPlace}_v(y)$。局部赋值给出 $\|y\|=q^n$，$n\in\mathbf Z$。Artin 类决定 Galois 元素在单位根上的作用，因为单位根的幂特征连续且交换，杀掉闭交换子群。对阶与 $p$ 互素的单位根，负次数测试的逆元作用为 $p^{fm}$ 次幂。通过取足够大的互素阶，两个不同的非负指数必可区分。见 [Artin 类](Gaussian/WeilCyclotomic.lean)、[单位根上的作用](Gaussian/WeilDegree.lean)、[次数检验](Gaussian/WeilDegreeRigid.lean)。

* 若 $n\leq0$，目标端 `AtPrime` 可实现同一局部类，次数 $-(-n)$。比较幂作用得到 $fm=f(-n)$。
* 若 $n>0$，改用 $y^{-1}$，两类互逆，作用的乘积必须平凡，从而 $fm+fn=0$，矛盾。

于是 $\|y\|=q^{-m}$。见 [force_norm](Gaussian/WeilForceNorm.lean)。这里使用了目标端的局部实现范围，单独的抽象支撑断言不提供该论证。具体比较中 $m=1$ 就够。对每个秩一特征，`Correspondence.forms` 与局部群乘法关系让一条首次读数决定所有幂次，见 [collapse_at](Gaussian/WeilCollapse.lean)。再应用 [mixed_rank](Gaussian/WeilMixed.lean) 和第一、二节。

### 路线 C　两边都有原始商

[original](Gaussian/WeilOriginal.lean) 将 `MainStatements₂.Langlands` 的局部坐标送入已有的 `Frames` 实现。`Candidate.IsQuotient` 中的 `characters` 第一分量给出 Galois 相容，`finite` 给出 `AtPrime`，`onto` 给出满性。见 [quotients](Gaussian/WeilQuotients.lean)。该定理仍显式要求对应的 `Laws`，不能把这个条件读作由 `IsQuotient` 单独推出。

## 四、唯一性及其准确范围

假设两边都有 `Clock` 分解 $Z=\mathbf R\times A$、$Z'=\mathbf R\times B$，紧因子 $B$ 可度量。假定两边满足有理层 `Laws`，原始同源关系成立，且 $\operatorname{Der}(B)$ 可由满足条件的群商分离。先有一张由紧比较提升得到并已校正到固定 Weil 投影的 $f$。对**任意**拓扑同构 $e:Z\to Z'$，有

$$
\bigl(\phi'e=\phi\ \land\ \mathrm{CenteredLabels}(e)\bigr)
\ \Longleftrightarrow\
\exists d\in\ker\phi',\quad e=\operatorname{Ad}(d)f.
$$

左边的 [CenteredLabels](Gaussian/WeilLabels.lean) 只对目标有理层、平凡时间作用的不可约 `URep` 要求其每个原始 `Attached` 关系沿 $e$ 保留。不可约性使用原定义中的非空性与交换子代数为标量。没有为第二张映射预设保持时间、紧因子、Frobenius 或其他数域的标记。

1. [weight_slope](Gaussian/WeilWeight.lean) 将有理 Artin 对数范数沿任意满投影拉回。紧因子上的连续实加性函数为零，实轴上为非零线性函数。两张映射在固定投影上相等，故第一坐标相同。无需事先指定斜率。
2. 目标 `aut` 给每个中心化不可约表示一个标签。源 `good` 和 `unique` 使两种拉回的迹相等。由实际的 Peter–Weyl 密度定理知第二坐标逐点共轭。对纯时间元素，单位元的共轭类只有单位元。由此把第二张映射恢复为紧群同构的标准提升。见 [不可约字符分离](Gaussian/WeilIrreducibles.lean)、[标签与共轭类](Gaussian/WeilClasses.lean)、[恢复分解](Gaussian/WeilDetect.lean)。
3. 逐点共轭传递 `Keeps`。由同源关系中的**唯一性分句**及中心同源核消失，得到一个 Galois 核内的紧共轭元。其投影是 $W$ 的中心元素，因为两张映射都在 $W$ 上且源满。它的 Galois 投影平凡，对数范数为零。
4. 为说明该中心元素 $u=1$，给定域 $F$ 和 $C_F$ 的连续酉特征 $\chi$。把它限制到来自 $\mathbf Q$ 的类。在 $C_{\mathbf Q}^1$ 上此限制具有统一有限阶界 $n$。证明先在单位元邻域内控制平方，再利用紧群的开子群有有限指数，见 [bounded_order](Gaussian/RationalOrder.lean)。取包含 $F$ 且相对次数为 $n$ 的倍数的有限 Galois 层。中心性使该层的 Artin 类不变，下降到一个有理范数一类。转移公式使原来 $F$ 上的值成为有理类提升的 $n$ 次幂。于是每个 $\chi$ 均取值一。再用 `IsWeil.limit` 得 [compact_center](Gaussian/WeilCenter.lean)，从而把共轭元压入真正的 Weil 核。
5. 反向把 $d$ 通过 $f$ 拉回，再作紧因子的内共轭。[adjusted](Gaussian/WeilAdjusted.lean) 验证保持所有需要的谓词。[automatic](Gaussian/WeilOrbit.lean) 给出原来只检验有理层的 $e$ 在每个具备对应律的数域上自动保留全部 `Attached` 关系，包括反方向。

**核查限制。** 有理层有限阶论证利用了 $\mathbf Q$ 的无穷处结构。它没有给出任意单个数域 $F$ 上同样的中心消失命题。单独给 $Z_F\to Z'_F$ 一张同构并要求延拓回有理层，需要另作证明。

## 五、输入审查

| 条件 | 已确定的来源或缺口 |
| --- | --- |
| `Isogenous` | 原文 [紧因子的同源结论](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/LanglandsGroupUniqueness/CompactFactorIsogeny.lean#L126-L135) 需两个 `IsLanglands` 数据及各自的分解。其定义包含商上的比较和唯一性，不能把它当作无内容的存在断言。[original_isogeny](Gaussian/OriginalIsogeny.lean) 形式验证两套名称下的定义等价，逐向转换无小子群与 `IsLie` 测试。大规模上游证明本身不在本批导入图内。 |
| 固定 Weil 映射 | [St_maps](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/LanglandsGroupUniqueness/Steps.lean#L22-L32) 给满足相应紧性条件的 Gaussian 数据提供有互反关系的满射。它是存在命题，任意另行指定的映射仍需核对。 |
| 目标分离性 | [subdirect 与 product](Gaussian/Subdirect.lean) 包括按坐标分离的乘积。[第 X 篇](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L742-L760) 给出 Weil 核的乘积分解，结合其将核识别为闭导群的引理，可在纸面上提供这一路线。还需把它与实例中的紧因子和伴随单性条件逐一对应。 |
| 全部自守律 | Gaussian 的 `Datum.IsLanglands` 包含所有域上若干分析、有限性与分离命题。形式定理不把“有标签”简写为这一整包条件。Tensor 文献中的同名对象及局部归一化仍需逐条翻译。只走 [projection_iff](Gaussian/WeilProjection.lean) 可避免假设完整同源定理，但要另给有理比较。 |
| 局部与几何 | 统一的全局同构和地方迹读数尚不保证整张局部群同态在一个元素下共轭，更未给出保持所有截面、度数、修改或交理论的几何等价。 |

[返回研究日志](ResearchLog.zh.md) · [全部检查范围](Verification.md)
