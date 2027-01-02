# 张量分解、扭曲与一般纤维

## 比较的对象和断言

固定任意 Gaussian World，令 G 为原文从线性关系构造的有限形状凝聚范畴，令 Gη 是 G 对所有秩零对象的 Serre 商。本节构造 Gη 的幺半结构。令 A 是 ATC 第一篇中采用相对闭包的算术系统的凝聚范畴，令 C 为它的原文一般纤维范畴。后者有原文给出的正合张量函子 A → C。我们没有把 C 定义成 A 的 Serre 商。

| 层次 | 排除的比较 | 还需什么 |
| --- | --- | --- |
| 整个凝聚范畴 | A → G 的范畴等价，允许每个二元张量积相差任意独立的可逆因子 | 只用秩一中性丛的张量作用，无须有限位 |
| 一般纤维 | C → Gη 保非零且在同构、二重直和和二元张量积上满足下述扭曲规则的任意对象指派 | 无位线要求，甚至不要求给态射的像 |
| 反方向 | G → A 及 Gη → C 在对象上逐对匹配张量积的等价 | [后续证明](ReverseTwists.zh.md) 在指定的秩和正合性输入下也排除逐对独立扭曲 |

同向结论只要求扭曲对象有右逆。双向的结论允许每个乘积的同构独立选择。见 [WithoutPlaces](Gaussian/WithoutPlaces.lean)、[WorldFibers](Gaussian/WorldFibers.lean)、[TwoTowers](Gaussian/TwoTowers.lean)、[GenericInvariant](Gaussian/GenericInvariant.lean)。形式化直接量化 gln 的 G。A、C 端形式化的是下列原文接口，尚未形式化 ATC 的系统存在性证明。关于这些范畴与底层几何的区别，见 [上一章](CategorySeparation.zh.md)。

## 把相对闭包压缩为两个实例

[原文的秩和度数](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2635-L2649) 对短正合列可加，非零对象的秩度数对字典序严格为正。由 [AdditiveMeasures](Gaussian/AdditiveMeasures.lean) 和 [ClosureWitness](Gaussian/ClosureWitness.lean) 的 `accounting`，这就给出本节所用的同构不变性、直和加法、核像公式、零对象秩零等。设 N(X) 表示度数为零且每个凝聚子对象度数非正。

* 若 N(X)，则 X 没有非零扭子对象。结合 [饱和与有理切分](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2657-L2681)，N 就是中性丛条件。由一个子对象对第一个直和因子的投影的核和像，N 对直和封闭。见 [NeutralSubobjects](Gaussian/NeutralSubobjects.lean)。
* 只需存在秩 1/2 的中性 X，且每个秩一中性 H 能产生一条 Pⱼ ≅ H⊗Pⱼ₊₁ 的链，链首中性且秩一。对其余 Pⱼ 不规定数值条件。这是 [相对闭包](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10772-L10786) 的直接特例。我们不使用所有正实秩的可逆性，也不依赖中性对象张量封闭。取 H = X⊕X 用一次，再取 H = P₀ 用一次。
* 在凝聚层，与任一秩一中性 Q 张量保持单态、秩、度数，由丛的正合性和张量公式直接得出。下文的新检验只需这三条性质。另一个可选的证明使用 J ↪ 1，秩一、负度数，且与中性对象张量保持单态并满足度数乘积公式。由 [有限位线](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2682-L2689) 取负位移即可。只用在第二条链首。
* 在一般纤维层，原文 A → C 加性，保持二元张量积，且像为零必使原秩为零。无须本质满、满或忠实。此时链首的非零性可由它的秩直接证明，位线不再需要。

在 Gaussian 的抽象语言中，[SharedMeasures](Gaussian/SharedMeasures.lean) 从 [Rules](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/Category.lean#L23-L40) 和原文 [constant_iff](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/RanksDegreesSlopes.lean#L226-L230) 推出 `IsConstant ↔ N` 和秩 1/2 见证。[CommonShift](Gaussian/CommonShift.lean) 从 [Twists](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Statement/Category.lean#L45-L49) 取长度一的商，导出 J 的全部性质。[common_action](Gaussian/WithoutPlaces.lean) 仅用 Rules 就给出张量作用的条件。此处仍须额外给出 `Common.Tail`。下文直接证明 G 不满足它。这个反证防止把相对闭包的结论误加到另一套公理中。

## 两条链的内在判据

在阿贝尔幺半范畴中，考虑下列对象与同构。

$$
P_j \simeq (X\oplus X)\otimes P_{j+1},
\qquad Q_j \simeq P_0\otimes Q_{j+1}\quad(j\ge 0).
$$

最初的凝聚判据另要求有非零单态 J → 1 与真单态 J⊗Q₀ → Q₀，二者无需诱导彼此。一般纤维判据只要求 Q₀ 非零。记这两个存在命题为 [Towers](Gaussian/TwoTowers.lean) 非空和 [Chains](Gaussian/GenericChains.lean) 非空。命题自身不包含任何数值、标记、坐标或指定的位。秩一的 Q₀ 配上 J 使第二条单态在度数上严格，给出凝聚判据。取一般纤维给出第二个判据。这两个存在命题在对象层逐对匹配张量积的范畴等价下双向不变。下面给出消去位线的一种替代判据。

### 不用位线的判据

记 U ≺ V 表示存在从 U 到 V 的单态且该箭头不是满态。在一般纤维判据的基础上，要求对每一对 U ≺ V 都有 Q₀⊗U ≺ Q₀⊗V。见 [StrictWitness](Gaussian/StrictWitness.lean) 的 Witness。这里不预先指定箭头之间的关系。这个条件只涉及范畴运算与箭头，具有相同的双向不变性。

在 A 中，非零余核和字典序严格正性保证 U ≺ V 时两端的秩度数对不同。与秩一中性 Q₀ 张量保持单态、秩和度数。因此新单态也不可能满。这是 [NeutralAction](Gaussian/NeutralAction.lean) 的证明，完全没有使用位线。

### Gaussian 的计算

记 cₙ 为大小为 n 的分次秩，R 为总秩。由 [ActualGrading](Gaussian/ActualGrading.lean) 的核像等式，cₙ 对每条短正合列可加。它在每个分次非负，c₀ 是整数，且 R = 0 当且仅当所有 cₙ 都为零。由 [原始纤维秩公式](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Sheaves/Slopes/Product.lean#L44-L51) 和 [分拆计数](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/SymmetricSequences.lean#L78-L92)，[ExactConvolution](Gaussian/ExactConvolution.lean) 得到

$$
 c_n(E\otimes F)=\sum_{i+j=n}\binom{n}{i}c_i(E)c_j(F),\qquad
 R(E)=\sum_n c_n(E)/n!,\qquad R(E\otimes F)=R(E)R(F).
$$

形式化的第一式是对实际有序分拆求和。按第一部分的大小分组，即上式。总秩乘法对任意两个凝聚对象成立，度数乘法仍只对满足条件的丛使用。

### 一条链检测另一条链

先在 G 内假设 R(Q₀) 非零。若 c₀(P₀) 为零，则把第二条链展开 n 步会使 Q₀ 的所有小于 n 的分次为零。对每个 n 都成立，矛盾。因此 c₀(P₀) > 0。第一条链给出所有 c₀(Pⱼ) > 0 且 c₀(X) > 0。整数性给出 R(Pⱼ) ≥ 1 及 R(X) ≥ 1。于是 R(Pⱼ) ≥ 2R(Pⱼ₊₁)，与 R(P₀) 是有限实数矛盾。

[GradedExclusion](Gaussian/GradedExclusion.lean) 把这个论证做成更弱的版本。每条分解的左端总秩只需不小于右端，而且右端在 n 以下的分次全零时左端也如此。这两个条件在传递时保持。特别注意，链的无穷长度不能直接由任意多个有限的存在命题推出。证明中的 Q₀ 以及 P₀ 分别是全程共用的对象。

## 为什么扭曲无效

**凝聚层。** 假设等价 F 从 A 指向 G，对于每一对 U,V，存在 I 使

$$
 F(U\otimes V)\simeq (FU\otimes FV)\otimes I,\qquad
 I\otimes I'\simeq 1.
$$

1. 在编织范畴中右逆也给出左逆，张量作用是等价。见 [InvertibleAction](Gaussian/InvertibleAction.lean)。这一步对每个扭曲对象分别成立。
2. 可逆对象的 c₀ 非零，否则它与逆的乘积在分次零处秩零，而单位的零次项非零。单位这一性质也可以对任一非零秩对象反复消去单位来证明。故两个因子的秩都至少为一，由总秩乘法，二者的秩都等于一。每个非零子对象同样秩一，因为与逆张量后得到单位的非零子对象。由此可逆对象必为丛。
3. 设 Z = FQ₀。每次加入可逆因子不减少总秩，也不生成新的低分次。因此 [StrictObstruction](Gaussian/StrictObstruction.lean) 的两条链论证给出 R(Z) = 0。又因等价反映零对象，Z 非零。
4. 写 Z 为区间下端包含到上端的商。把两个端点各自以下端为零的方式表示为丛 U 和 V，原包含给出 U ≺ V。真性来自 Z 非零。由 R(Z) = 0 得 R(U) = R(V)。这个构造使用 [实际区间的包含与核像](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/Abelian.lean#L133-L168)，无需假设有某个素位。
5. 用准逆把 U ≺ V 拉回 A。由 Witness，与 Q₀ 张量后仍有严格包含。再送到 G，得到 Z⊗U 和 Z⊗V 分别扭曲之后仍有严格包含。两端都是秩零，度数分别为 R(U)d(Z) 与 R(V)d(Z)，因为 U、V 和各扭曲对象是丛，扭曲对象秩为一。两端秩和度数都相同，与真单态的非零余核矛盾。见 [TorsionPresentation](Gaussian/TorsionPresentation.lean) 和 [WithoutPlaces](Gaussian/WithoutPlaces.lean)。

有位线时还可改用 FJ ↪ F1 及真单态 (FJ⊗Z)⊗I ↪ Z。由本质满和张量比较可知 F1 有右逆，故 FJ 是秩一丛。两端同秩同度仍导致矛盾。见 [TwistedTowers](Gaussian/TwistedTowers.lean)、[CoherentTwists](Gaussian/CoherentTwists.lean)。

上述论证在 A → G 方向使用扭曲。若只给反向扭曲比较，取准逆后，扭曲对象的原像是否可逆必须另证。不能通过简单交换方向得到更强结论。

**一般纤维层。** [MovingDoubles](Gaussian/MovingDoubles.lean) 的 Moving 只要求一个对象指派 u，满足以下规则。写 V ∼ W 表示 V 同构于 W 张量某个有右逆的对象。

* 非零对象的像非零。同构的 X,Y 满足 u(X) ∼ u(Y)。
* u(X⊗Y) ∼ u(X)⊗u(Y)。
* 存在 Y ∼ u(X) 与 Z ∼ u(X)，使 u(X⊕X) ∼ Y⊕Z。

每个出现的扭曲都可独立选择。两份 X 的代表可以不同，也不需要 u 是满射、单射或来自函子。若从扭曲轨道上选择代表得到了满足这些规则的比较，同样被排除。这一表述没有假定扭曲轨道上天然存在直和，也未排除舍弃直和的操作。

## 取商和选择代表如何处理

1. 由非负可加性，总秩为零的对象构成 Serre 子范畴 T。对核和余核均属于 T 的态射 f，右正合性和乘法公式保证 U⊗f 的余核属于 T。其源、靶等秩，故核也属于 T。另一侧由编织约化到这一侧。[TensorLocalization](Gaussian/TensorLocalization.lean) 验证局部化条件。[CanonicalFiber](Gaussian/CanonicalFiber.lean) 用 Mathlib 构造阿贝尔幺半范畴和强幺半局部化函子。
2. 每个 cₙ 和 R 都对短正合列可加，并在 T 上为零。商中同构的对象可由左分式表示同构，其中两条腿均在局部化中可逆。由 Serre 局部化的可逆性判据，两条腿的核余核均在 T。因此任意代表上的 cₙ 与 R 相同，见 [SerreDescent](Gaussian/SerreDescent.lean)。
3. 把商中的两条链逐项选回 G。商中非零恰好排除代表总秩零。即使乘积或某个可逆因子的逆等式只在商中成立，上一条仍可读出秩和消失分次。两份独立扭曲的对象的和由可加性给出相同的单向估计，便可应用两条链的矛盾。这里没有把商中的同构当作 G 中的同构。整个证明甚至不需要把商中的可逆对象提升为 G 中的可逆对象。
4. 反过来，若在 G 内假设 Common.Tail，取 G 自身的局部化函子作为一般纤维就会得到矛盾。故 G 不满足这个闭包性质，见 [fails_tail](Gaussian/WorldFibers.lean)。

## 结论的精确限度

正数重标度不会改变上述两个纯范畴存在命题，也不会改变秩零对象的集合。所用数值只是用原来的规范在各侧证明存在或不存在。我们没有声称任意重标度仍满足原文的单位规范或秩乘法。

这里得到的是指定辅助范畴及指定商的差异。若另取较大的 Serre 子范畴，可能消去新的正秩对象。若改为某个下降子范畴，也可能失去所需的链。码的其他实现、两边最终都保留下来的截面代数、修改或底层空间能否重建这两个判据，仍需独立证明。
