# 忘掉张量以后，哪些范畴依然不同

## 结论和边界

这次可以直接问普通范畴是否等价。答案对下表的三个指定比较都是**否**。等价可以任意移动对象，不需要给出秩、度数、单位、有限位、截面、张量或任何标记的对应。

| Gaussian 一侧 | ATC 一侧 | 排除的关系 |
|---|---|---|
| 任意 World 的反向实现 $G=\operatorname{Obj}(L)$ | 使用相对闭包得到的相干范畴 $A$ | 等价及反等价 |
| 秩零 Serre 商 $G_\eta$ | 同一算术系统的一般纤维范畴 $C$ | 等价及反等价 |
| $G$ 的无扭对象全子范畴 | $A$ 的无扭对象全子范畴 | 普通等价，连正合结构也无需预先对应 |

[主定理 PlainSeparation](Gaussian/PlainSeparation.lean) 的 `no_plain_equivalence` 和 `no_bundle_equivalence` 完成以上三项。`separate` 还排除了前两行交叉配对。向量丛一行不声称排除反等价。

**适用范围。** 左侧的 $G$ 是 gln 在 [hasCode_iff 的反向证明](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/Main.lean#L15-L22) 选用的具体实现，使用 [World 的默认层结构](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Sheaves/Main.lean#L7-L12)。右侧的 $A,C$ 是 ATC I 在 [算术构造末步](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L11013-L11022) 或 [共同扩张](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L11870-L11885) 应用相对闭包后的整套范畴。这里不要求右边一般纤维函子本质满，也不将 $C$ 预先认作 $A$ 的 Serre 商。

Lean 直接使用锁定版本的 Gaussian 定义。ATC 是论文输入。形式化的是下述原文后果推出结论的全部推理，没有在 Lean 内重建 ATC 的存在定理、相对闭包或集合论构造。这里比较的是两套构造所用的整套辅助范畴。若只保留两边某些共同生成的对象，或允许给 Gaussian 另加任意扩张对象，比较对象就变了。目前没有把这三项差异下降到底层流、有限覆盖、全局群或裸几何。

## 从原文到假设

### Gaussian

[Shape](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/SymmetricSequences.lean#L101-L102) 由单位、block、和与积有限递归生成。[原文对象](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/Abelian.lean#L9-L15) 给定形状 $s$ 和两个族 $B\le T$。按 `(shape,bot,top)` 顺序，考虑
$$
(s,\bot,\top)\ \longleftarrow\ (s,\bot,T)\ \longrightarrow\ (s,B,T).
$$
左箭头是单态，右箭头是满态。[包含箭头、核像计算和判据](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/Abelian.lean#L141-L170) 直接给出这两点。[GaussianPresentation](Gaussian/GaussianPresentation.lean) 用独立的可数编码覆盖全部形状，不要求族 $B,T$ 的选择可数。它还用正合、本质满的商函子把结论传到 $G_\eta$。

丛使用 [IsBundle 定义](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/Category.lean#L14-L20)。上图的中间对象下端为零，按 [饱和判据](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/RanksDegreesTorsion.lean#L98-L105) 是丛。原文的 `Bridge.bundle_of_inj` 和 `Bridge.ev_unit_inj` 给出对子对象封闭。[GaussianBundlePresentation](Gaussian/GaussianBundlePresentation.lean) 直接证明覆盖性和封闭性。

### ATC

[RelativeSystem](Gaussian/RelativeSystem.lean) 的 `Relative` 只涉及 **一边** 的内部函子 $P:A\to C$。逐项核对如下。

1. [一般纤维和秩](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2633-L2652) 给出两个对称阿贝尔张量范畴及正合的 $P$，一般纤维秩 $r$ 是非零对象上严格正的可加实值函数，张量正合且秩相乘。相干秩定义为 $r(PX)$。正文主要结论对 $P$ 只用保单态和满态。后文涉及核与余核的取商结论使用正合性。
2. 同段说明单位是丛，每个相干对象都是某丛的商。`torsionFree` 用所有单态 $Y\hookrightarrow X$ 检验 $r(PY)=0\Rightarrow 1_Y=0$。这是没有非零扭子对象的直接表述。`Covers` 正是每个对象都有来自该全子范畴的满态。
3. $P$ 保张量。为减少对“保单位”措辞的依赖，接口仅取一个一般纤维同构于单位的对象 $H$，可取 [任一有限位的位移线](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2682-L2688)。从 $P1\otimes PH\simeq P(1\otimes H)\simeq PH$ 得 $P1\simeq1$。另取一般秩为一的对象，左单位律和秩乘法直接推出 $r(1)=1$。
4. [Relative closure](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10772-L10786) 明确给出每个正实秩的可逆中性对象。[证明中的加权整数分次](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10881-L10885) 同时返回对象及其逆。这足以满足 `ranks` 中的 $X\otimes Y\simeq1$。仅有每个秩的中性对象不足以作这一步推理。此处没有使用常值链、度数或旧的扭曲不等价定理。

ATC I 在 [本节开头](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2635-L2639) 明确援引 H 的第 5.1 至 5.4 节。进一步核对 [H 的相干算术范畴定义](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L31212-L31225)，一般纤维函子明文为正合、对称幺半、保秩，相干张量双可加且右正合。因而后文最后一个商结论用到的态射层保张量有直接依据。H 使用的两个范畴符号依次对应本文的 $A,C$。

以上条件没有假设从 Gaussian 到 ATC 的函子、简单对象的分类、不可数性结论或两个系统的共同坐标。对所有原始算术系统普遍断言第 4 条将超出这段原文。

## 不变量和证明

### 可数族是否已足够

记 $S\preceq X$ 表示存在 $W\hookrightarrow X$ 和 $W\twoheadrightarrow S$。令 $\mathcal P(B)$ 表示存在可数族 $X_n$，使每个 $S$ 都满足某个 $S\preceq X_n$。[CountablePresentation](Gaussian/CountablePresentation.lean) 证明这是普通范畴不变量。在阿贝尔范畴里，拉回满态仍是满态，故 $\preceq$ 可传递。取反范畴时，先取商再取子对象的表示也可借此改写为先取子对象再取商。因而 $\mathcal P$ 在阿贝尔范畴中还对反等价不变。保单态和满态、且每个目标对象都是某个像的子商的函子也传递 $\mathcal P$。

### 简单子商的有限性

设 $r$ 是非负可加实秩，$a>0$。固定 $X$。其满足 $r(S)\ge a$ 的简单子商只有有限种同构类型。这里既不假定范畴有有限长度，也不假定秩离散。

* 对 $f:X\to Y$ 和 $W\hookrightarrow X,\ W\twoheadrightarrow S$，将后一个箭头限制到 $W\to Y$ 的核。非零时由简单性得满态，故 $S\preceq\ker f$。为零时满态通过 $W\to Y$ 的像下降，故 $S\preceq Y$。这是 [SimpleOccurrences](Gaussian/SimpleOccurrences.lean) 的分解引理。
* 若有合格的 $S$，选表示 $W\hookrightarrow X,\ p:W\twoheadrightarrow S$。先在 $W\subset X$ 处分解，再沿 $p$ 分解。所有合格的简单子商都来自 $\ker p$、$X/W$ 或 $S$。来自 $S$ 的简单子商同构于 $S$。前两部分的秩和为 $r(X)-r(S)$，各自至多为 $r(X)-a$。对满足 $r(X)<na$ 的自然数 $n$ 作归纳即可。证明见 [FiniteSimpleSpectrum](Gaussian/FiniteSimpleSpectrum.lean)。
* 若每个非零对象的秩严格正，令 $a$ 遍历 $1/(k+1)$。对可数族再取可数并，得到其所有简单子商只有可数种同构类型。[CountableClasses](Gaussian/CountableClasses.lean) 实际证明任意同构不变量的取值可数，并以对象的同构类作为集合给出内蕴版本。该结论适用于从满足 $\mathcal P$ 的范畴经保单态、满态函子得到的全部像的简单子商。

### 为什么一般纤维有不可数多个简单对象

对任意单态 $I\hookrightarrow1$ 取余核 $1\twoheadrightarrow Q$。态射
$$
 I\otimes1\longrightarrow I\otimes Q\longrightarrow1\otimes Q
$$
前满后单，复合经单位约束等于零，故 $I\otimes Q=0$。秩乘法及正性推出 $I=0$ 或 $Q=0$。单位自身秩为一，因而简单。与可逆对象张量给出自等价，所以每个可逆对象都简单。详见 [GenericUnit](Gaussian/GenericUnit.lean)、[SimpleInvertibles](Gaussian/SimpleInvertibles.lean)。

每个正实秩都出现为某个 $PX$ 的秩，且 $PX$ 可逆。不同秩的简单对象不可能同构。若 $\mathcal P(A)$，将可数族送过 $P$ 即矛盾。若 $\mathcal P(C)$，在 $C$ 内用恒等函子也得到矛盾。这里秩只用来在同一边区分简单对象。[CommonMissingRank](Gaussian/CommonMissingRank.lean) 进一步证明，即使有可数多个来源和不同的保单态、满态函子，也有一个共同遗漏的正秩，该秩的每个可逆对象都没有出现在这些像的子商中。

### 为什么可以只比较向量丛

满态在全子范畴和周围的阿贝尔范畴中可能不同。用极端满态替换丛范畴内的满态。极端满态指不能经过真子对象分解的满态。把上述可数族判据作此替换得到 $\mathcal P_{\rm ext}$。

设 $J:B\to A$ 全忠实，像对子对象封闭且满射覆盖 $A$。则
$$
 \mathcal P(A)\quad\Longleftrightarrow\quad\mathcal P_{\rm ext}(B).
$$
测试单态时可先用来自 $B$ 的满态覆盖任意测试对象，故 $J$ 保单态。若 $Jp$ 满，则 $p$ 经过任何单态分解时，该单态在 $A$ 中又满又单，因而是同构，故 $p$ 极端满。反过来，若 $p$ 极端满，则 $Jp$ 的像仍在子范畴内。把像分解拉回 $B$，像的包含必为同构，故 $Jp$ 满。覆盖可数族并沿覆盖拉回子对象给出正向。把丛的极端满态与覆盖满态复合给出反向。见 [CoveredSubcategory](Gaussian/CoveredSubcategory.lean) 和 [BundleReconstruction](Gaussian/BundleReconstruction.lean)。

假如两边丛范畴等价，将等价与右侧包含函子复合，覆盖和对子对象封闭性仍成立。左侧丛的 $\mathcal P_{\rm ext}$ 就会推出 $\mathcal P(A)$，矛盾。这一步只用了全忠实、覆盖与子对象封闭性，故不必先重建丛的正合结构。

## 两边取商还能怎样比较

以下的商均指阿贝尔范畴的 Serre 商。张量理想指 $X\in T$ 时对所有 $Y$ 都有 $X\otimes Y\in T$。真理想不等于全范畴。记 $N=\ker P$，由秩严格正性，它恰是秩零类。

| 操作 | 可数族判据 |
|---|---|
| $G$ 或 $G_\eta$ 的任意 Serre 商 | 满足 $\mathcal P$ |
| $C$ 对任意真张量 Serre 理想取商 | 不满足 $\mathcal P$ |
| $A/T$ 且 $T\subseteq N$ | 不满足 $\mathcal P$，无须张量条件 |
| $A/T$ 且 $N\subseteq T$ | 若满足 $\mathcal P$，幸存的可逆对象的秩至多可数。真张量理想情形不可能满足 |
| $A/T$ 且 $T$ 与 $N$ 不可比 | 在下述条件下得到严格必要条件，尚无完整判定 |

正式推论见 [QuotientComparison](Gaussian/QuotientComparison.lean)。表格前四行排除相应商之间的普通等价，即便双方重新挑选代表、扭曲张量、重标度或忘掉全部数值。约束落在取商操作上，不要求之后的比较函子保张量。

### 分母如何处理

第一行只用商函子正合且本质满。第三行由 [TorsionQuotients](Gaussian/TorsionQuotients.lean) 证明。$P$ 消去 $T$，故经商下降为正合函子。这样 $A/T$ 中的可数族仍会在 $C$ 中产生不可数多个简单子商。

第四行要允许杀掉正秩对象，不能再假设 $P$ 下降。设 $L:A\to A/T$，$U$ 幸存且 $PU$ 简单。对任意 $g:W\to U$，此时
$$
 Lg=0\quad\Longleftrightarrow\quad Pg=0.
$$
若 $Pg=0$，则原范畴中的像对象 $\operatorname{im}g$ 在 $N$ 中，故 $Lg=0$。若 $Pg\ne0$，它满射，因而余核在 $N$ 中，$Lg$ 也是满态，目标非零。

设 $LU\preceq LX$。通过两次右分式表示找到同源箭头 $f:W\to X,\ g:W\to U$，使 $Lf$ 单而 $Lg$ 满。令 $e:W\twoheadrightarrow\operatorname{im} f$。$Le$ 单，故 $L$ 消去 $\ker e\to W$，上述等价推出 $P$ 消去其与 $g$ 的复合。$Pg$ 非零且满，因正合性它经过 $P(\operatorname{im} f)$ 下降为满态。这就证明 $PU\preceq PX$。

把商中可数族的代表选到 $A$ 中，再由简单子商有限性得结论。在真张量理想下，可逆对象一定幸存，因为否则张量其逆会杀掉单位。第二行用相同论证，取 $P$ 为一般纤维范畴的恒等函子。证明链为 [CommonSource](Gaussian/CommonSource.lean)、[SurvivingSimple](Gaussian/SurvivingSimple.lean)、[LiftSimple](Gaussian/LiftSimple.lean)、[CountSurvivors](Gaussian/CountSurvivors.lean)、[TensorIdealQuotients](Gaussian/TensorIdealQuotients.lean)。

### 仍可能逃开这个判据的商

设 $T$ 是 $A$ 的真张量 Serre 理想。还使用 $A$ 的编织、相干单位是丛，以及最后一步的 $P$ 强幺半性。若 $A/T$ 等价于任何满足 $\mathcal P$ 的范畴，则以下三件事**必须同时成立**。

1. $T$ 与 $N$ 互不包含。
2. 存在 $K\hookrightarrow 1$，满足 $K\in T$ 且 $r(PK)=1$。
3. 每个商对象都同构于某个扭对象的像，原秩已经无法在同构类上保持。

若 $T$ 不杀单位的任何非零子对象，与逆对象张量表明它也不杀可逆对象的任何非零子对象。单位为丛，故一般纤维函子的核同样满足这条性质。检验指向可逆对象的箭头的像即可再次得到 $Lg=0\Leftrightarrow Pg=0$，上面的分式论证仍然矛盾。因此 $T$ 杀掉某个非零 $i:K\hookrightarrow1$。$Pi$ 是到简单对象的非零单态，故为同构，得到第 2 条。

对任意 $X$ 考虑 $f:K\otimes X\to1\otimes X\simeq X$。这里需要在态射上保张量。$Pf$ 是同构，$\operatorname{coker} f$ 是扭对象。另一方面 $K\otimes X\in T$，故 $X\to\operatorname{coker} f$ 在商内可逆。由本质满得到第 3 条。见 [UnitSubobjects](Gaussian/UnitSubobjects.lean)、[LossOfIdeal](Gaussian/LossOfIdeal.lean)、[TorsionCollapse](Gaussian/TorsionCollapse.lean) 和 `price`。没有据此断言这种商存在，也没有证明所有这类商均不等价。

## 逆向审查与还缺的命题

* 形状可数不代表对象可数。证明只需每个对象可由一个形状对象先取子对象再取商。实值秩可任意接近零，不能直接套用有限长度或 Jordan–Hölder 定理。正下界分层负责处理这一点。
* 正向证明没有假设简单对象在商下自动提升。第四行通过分式、检测零态射和核保持得到单向的子商提升。没有假设一般纤维函子全忠实。
* 选取不同的高阶扩张，可能改变 $\mathcal P$。在双方都限于小的共同生成部分时，本判据可能失去区分力。要得到底层几何不等价，还需证明几何本身能内蕴恢复这里的整套范畴，或在强扩张和缩小后找到仍可辨别的不变量。相反，若要证明某个共同部分等价，需要构造函子并验证全忠实、生成和下降。
* 目前在这组指定模型上能明确定位到第四阶段。无需把第四阶段证明预设的数值对应施加到比较上。前三阶段仍有原始标记、局部嵌入和跨来源输入未核实，不能据此断言第四阶段是最早的差异。

## 文本版本

上面 ATC I 的原文链接指向同一固定提交。独立复取的全文与本地核读的 1,540,629 个字节完全相同，SHA-256 为 `75024a426419d06ab594ea704c799efc0fc2699840c9c6ac4eeda939b87fbd7e`。这项检查确定引用的版本，原文到 Lean 接口的解释仍由读者逐条核对。

## 后续检验

[缩小范畴的定理](GeneratedCategories.zh.md) 证明，可在保留指定两列对象及其所有子商、有限张量、子对象偏序和态射时，严格缩小相对闭包的两套范畴，并使这个可数性判据失去区分力。
