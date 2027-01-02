# 一个严格差异发生在哪里

对读者最重要的限定是比较对象的范围。这里比较两份原文实际用到的**整套辅助范畴**。

* Gaussian 一侧固定任意 `World L`，取 gln 用来把码实现成范畴的 `GaussianFoundations.Converse.Obj L`。记为 G。原文 [hasCode_iff 的反向构造](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/Main.lean#L15-L22) 明确选择了它。[exists_code](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/Code.lean#L77-L97) 把码的子对象放在自由 block 上。[World.sheaves](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Sheaves/Main.lean#L7-L12) 提供默认的层结构。
* ATC 一侧取 I 篇中应用 [相对闭包命题](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10772-L10798) 所得的完整算术系统的凝聚范畴 A，要求有一个正权有限位。论文在 [算术构造末步](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L11013-L11022) 及 [共同扩张](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L11870-L11885) 使用这一步。下文逐项写明所用的命题后果。

**定理。** 在上述条件下，不存在 A 与 G 的范畴等价，使每对对象的张量积在两侧对应到同构的对象。两个方向都成立。各对对象的同构可各自选择，无须自然性或结合相容性。无需指定单位、向量丛、度数、秩、中性对象、标记、流或任何局部图的对应。

更强地，从 A 到 G 不存在忠实、保单态和零态射的函子，同时按对象匹配单位和二元张量积。此处的强结论有方向性。对于反方向，我们排除等价，并未排除忠实嵌入。

**形式化范围。** [WorldSeparation.lean](Gaussian/WorldSeparation.lean) 中的 `Profile.separation` 及 `separation_reverse` 直接量化 gln 的 World 与上述 G。[no_embedding](Gaussian/NoCoherentEmbedding.lean) 和 [CoherentSeparation](Gaussian/CoherentSeparation.lean) 允许任意满足原有公理的层结构。A 是满足 [Factor.Closure](Gaussian/RelativeClosure.lean)、[Factor.Place 和 HasDoubles](Gaussian/PlaceLine.lean) 的任意阿贝尔幺半范畴。Lean 验证从这三个接口到结论的全部推理。ATC 的原始论文是数学文本，将其映射到接口的论证在下一节。论文构造本身尚未转成 Lean。

## 逐项核对 ATC 接口

1. [秩、度数和丛](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2635-L2656) 给出一般点的秩、张量积乘法、凝聚对象的秩度数对的字典序严格正性，以及与丛张量的正合性和度数公式。中性丛度数为零，故非零中性丛秩严格正，秩一中性丛非零。
2. 由 [中性定义](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2657-L2680) 和 [斜率测度刻画](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2803-L2815)，中性丛的斜率测度集中在零。取斜率阈值为零得正部积分为零，再由一阶矩为零得负部积分为零。逆推同样成立。完整系统中的张量卷积因此保证中性丛的乘积仍中性。这一步用到 [完整系统条件](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2700-L2705)。
3. 中性丛 X 的每个凝聚子对象度数非正，因为饱和只增加一个非负度数的扭商。反过来，只需检查凝聚子对象即可。每个有理切分有饱和代表，无理切分的度数约定为负无穷。对 X⊕X 的任一子对象，投影到第一项，核嵌入第二项，像嵌入第一项。两项度数均非正，故总度数非正。扭子对象若非零应有严格正的度数，所以直和是丛。度数和秩可加。这就给出 HasDoubles 仅需的秩二分之一情形。
4. 取 [有限位线](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2682-L2689) J 为负位移的单位，包含到零位移的单位中。其一般纤维不变，秩一，度数严格负。与任一中性丛张量保持单态，度数按乘积公式变化。对秩一中性丛 X，有 d(J⊗X) < d(X)。所以 J⊗X → X 仍是真单态。没有要求其像在 G 中是任何预先指定的位。
5. [相对闭包结论](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10772-L10787) 给出每种正实秩的可逆中性丛，也给出对任意秩一中性序列 Hᵢ 的秩一中性序列 Pⱼ，使 Pⱼ ≅ Hⱼ₊₁ ⊗ Pⱼ₊₁。原文给出 [加权整数分次与截断超幂的构造](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10881-L10892)。这里实际只用常值 Hᵢ。关键量词在于所有 j 属于一条链，任意多条分别有限的链未必足够。

## 证明的一条主线

令 R(E) 为 G 的总秩。对每个分次 T，定义

$$
c_T(E)=\operatorname{rk}(\operatorname{sat}(E_{\mathrm{top},T}))
-\operatorname{rk}(\operatorname{sat}(E_{\mathrm{bot},T})).
$$

G 把对象表示成一个对称族的区间。分次 T 由有限多组互不冲突的块组成，记其大小为 |T|。总秩是按大小 n 聚合的有限加权和，权重为 1/n!。本证明只在计算中使用这种表示，比较函子不必尊重它。

### 1. 表示变动无法改变分次秩

[GradeRank](Gaussian/GradeRank.lean) 在每一纤维上对态射的图作两次核像计算，推出

$$
s_T(\operatorname{range} f)+s_T(\ker f)
=s_T(E_{\rm top})+s_T(F_{\rm bot}),\quad f:E\to F.
$$

其中 s 是该纤维饱和后的秩。同构的核与像分别为源下端和目标上端，所以 c 是同构不变量。形状的有限上界本身可以随表示改变，只需要每个对象各有一个上界。

在空分次上，饱和空间仅用空支撑。标量子空间与自身独立，故其秩 a 满足 a²=a。沿坐标递推，任意有限维空支撑子空间的秩均为整数。见 [CoherentUnit](Gaussian/CoherentUnit.lean) 和 [GradeIntegral](Gaussian/GradeIntegral.lean)。所以 c₀(E) 是非负整数，且 c₀(E) ≤ R(E)。若 R(E) < 1，则 c₀(E) = 0。

### 2. 张量反复出现需要正的常数项

[GradeProduct](Gaussian/GradeProduct.lean) 给出两条信息。

* R(E⊗F) ≥ R(E)R(F)。对下端的两项用模格加法，它们的交至少包含两个下端的乘积。此处对任意凝聚对象只使用这个方向。
* 若 T 的每种有序分拆中，总有一个因子在相应分次上的 c 为零，则 c_T(E⊗F) = 0。每个分拆里已有一个下端的乘积达到上端的秩，再对所有分拆求和。

因此若 R(E) < 1，链 Pⱼ ≅ (E⊗Dⱼ)⊗Pⱼ₊₁ 迫使 P₀ 在任意有限分次上秩都为零。具体地，展开 n 层就消去大小小于 n 的所有分次。取 n 为 P₀ 自己的形状界即得 R(P₀) = 0。等价地，链首秩非零就必有 R(E) ≥ 1。没有给 Dⱼ 规定秩。见 [RankThreshold](Gaussian/RankThreshold.lean)。


### 3. 如何识别非零秩

设 F 是上述忠实函子。将位线单态送到 G，得到非零单态 I → 1。由于单位是丛，I 是丛。空支撑的一维计算说明 I 秩至多为一且只能取零或一。秩零会使这条单态为零，故 R(I) = 1。

若 Y 为 A 中秩一中性丛，则 I⊗FY → FY 是真单态。这里允许先用任意同构识别源与靶。忠实函子反映满态，所以保持这个单态的真性。若 R(FY) = 0，由 I 为丛，秩度数公式给出两端秩与度数都相同。非零余核将有零秩与零度数，违反严格正性。故 R(FY) > 0。见 [IdealTest](Gaussian/IdealTest.lean) 和 [NeutralLowerBound](Gaussian/NeutralLowerBound.lean)。

### 4. 下界与上界相撞

* 对任一正秩中性 X，选中性 D，秩为 X 的秩的倒数。对 H = X⊗D 取常值序列的分解。上一步给出 R(FP₀) > 0，张量反复出现的条件给出 R(FX) ≥ 1。
* 若 H 自身为秩一中性，重新取 H 的常值分解。写 b = R(FH)，aⱼ = R(FPⱼ)，则 aⱼ ≥ b aⱼ₊₁ 且每项至少为一。若 b > 1，则 a₀ ≥ j(b−1) + aⱼ，对任意 j 都成立，矛盾。故 b ≤ 1。
* 取 X 秩为 1/2，H = X⊕X。第一步给 R(FX) ≥ 1，第二步给 R(FH) ≤ 1。即使 F 不保直和，第一条包含的余核仍容纳第二个 FX，因为投影在第一项上为零，在第二项上给恒等。于是 R(FH) ≥ 2R(FX)，矛盾。见 [DoubleBound](Gaussian/DoubleBound.lean) 和 [NoCoherentEmbedding](Gaussian/NoCoherentEmbedding.lean)。

### 5. 两个方向的等价

若 F 是等价，可取 Y 使 FY ≅ 1。由 F1 ≅ F1⊗FY ≅ F(1⊗Y) ≅ FY 恢复单位匹配。若给的是反向等价，可以先把每对张量积的同构沿准逆转移，再用以上推理。详见 [CoherentSeparation](Gaussian/CoherentSeparation.lean)。这排除了所有满足所述弱相容性的等价。整个证明没有比较两侧的数值规范，改变计量单位也不会制造这样的等价。

## 独立检查及适用边界

* 对原始线性关系的区间，[DiamondCuts](Gaussian/DiamondCuts.lean) 在任意区间中构造三个两两互补的切分。该构造用额外支撑，并非固定一块的子对象。保持端点及交并的映射若取值于分配格，就会合并端点。另一方面，具有正的乘法秩及相应张量正合性的非退化一般纤维范畴中，单位是单对象，因为真子对象与相应商的张量积为零。[MissingUnit](Gaussian/MissingUnit.lean) 仅排除能把这种区间按上述方式送到单位的构造。不能由此排除一般的下降或更换实现。
* [BlockDiamond](Gaussian/BlockDiamond.lean) 单独在指定块的支撑范围内构造互补三元组。结合 [BlockObstruction](Gaussian/BlockObstruction.lean)，若加性函子把这个块送到一个非零对象，则后者不可能可逆。原文的块本身秩一、度数零且常值，[BlockMeasure](Gaussian/BlockMeasure.lean) 直接验算了这三点。原文没有宣称所有这类对象均可逆。仅此一项也不足以排除任意等价。
* [NeutralComparison](Gaussian/NeutralComparison.lean) 给出不使用位线的另一条路。若要求中性像覆盖 Gaussian 全部秩一常值对象，块将被迫有无限张量分解，而它每次把分次至少提高一。有限形状迫使链首为零。主定理去掉了覆盖要求和中性对应要求。
* Gaussian 原文关于码的结论是存在一个实现。这里选用的是该文给出的具体反向构造。逻辑上，一个码还可能在不同的更大范畴中实现。ATC 一侧则指定采用相对闭包的系统。换成闭包前的子范畴，链可能离开该子范畴。因此本定理未断言两份原文的所有实现均不等价，也不决定两个群、栈、可下降对象、导出范畴或全部上同调理论的比较。要把结论传到其他层次，需要证明相应层次的等价能恢复这里的对象及运算。
* 验收区分了直接导入的 Gaussian 定义、作为 Lean 假设的 ATC 后果、以及数学论文到这些假设的逐项核对。[验证记录](Verification.md) 给出复核命令。各定理均以给定模型为条件，这些存在性前提本身没有在本项目中全部构造。

## 后续检验

[一般纤维与扭曲](FiberSeparation.zh.md) 给出另一条证明，使用两次常值序列，免去中性乘积和所有正实秩的可逆性假设。在指定的正向比较中还允许独立的可逆扭曲。
