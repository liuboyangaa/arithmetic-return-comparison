# 分歧过滤、全部接触测度与原始交叉行

这一组结果把[周期几何点](GeometricPoints.zh.md)与原始行联系起来。在固定的 Gaussian 表示中，交叉行上算出的返回群，几乎处处就是由算子图像求值得到的几何点的整个分解群。即使两个群在时间与 Galois 投影以后相同，这个结论也不能靠投影的相等推出。R4 给出控制投影核的论证。

Gaussian 部分直接导入原始证明。[Arithmetic Tensor Curve I，有限层颜色公式](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L24820-L24838)和[点的算术位置](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26408)用于文字比较，未把 TeX 中的结论当作 Lean 公理。

## R1 · 有过滤的局部 Weil 商

设 $N$ 为 Gaussian 覆盖，$Z$ 为其流，$\gamma$ 满足余有限 Frobenius 检验 `CoversGal`。取任意真正的算子表示 `PresentsCover`。对任一 $p$ 上的几何点 $x$、该点的任一完备化 $B$，令 $v$ 为从 $D_x$ 唯一重建的代数处。则有实现 $v$ 的嵌入 $\iota:\overline{\mathbf Q}\to\overline{\mathbf Q}_p$ 和连续开满同态

$$
 w:D_x\longrightarrow W_{\mathbf Q_p},\qquad
 t(z)=\deg(w(z))\log p,\quad \gamma(z)=\operatorname{res}_\iota(w(z)).
$$

其核恰为 $D_x\cap\ker\gamma$。它把 $B$ 的每个分歧子群满射到相应 Weil 分歧子群。证明见 [local_quotient](Gaussian/LocalQuotient.lean)。先把余有限检验降到时间和 Galois 商，取商曲线的通常局部处，再用周期群的开商与完备化的下降。这里没有假定有从 Weil 群回到 $D_x$ 的截面。

[UpperNumbering](Gaussian/UpperNumbering.lean) 在绝对 Galois 群内用所有实现同一处的嵌入定义 $I_v^r$。它们给出同一个子群，因为更换嵌入只产生分解群共轭，局部分歧群在此共轭下不变。[UpperStart](Gaussian/UpperStart.lean) 对每个 $v\mid p$ 证明嵌入存在、群紧致递减、全交平凡。对所重建的处以及 $-1<r\le0$，所得群是通常的惯性群。Gaussian 的参数取 $s=r+1$，所以

$$
 \gamma\big(\mathrm{geoRam}_B(r+1)\big)= I_v^r.
$$

这里的参数延拓到 $r\le -1$ 仍按原库的惯性过滤定义，不能用它替代经典编号 $-1$ 处的整个分解群。原库 [UpperNumbering 的 Herbrand 公式及有限扩张判据](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/QuaternionForms/Ramification/LocalFields/UpperNumbering.lean#L10-L56) 和 [exists_ram_iff](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/QuaternionForms/Ramification/LocalFields/UpperNumbering.lean#L177-L189) 解释了这一平移。比较到经典有限扩张的上编号时使用上编号的商相容性。Lean 结论直接使用上述绝对过滤的像。

## R2 · 有限处与无穷处的全部测度

设 $f$ 是从绝对 Galois 群到第二可数 Hausdorff 拓扑群的连续同态，目标取 Borel 结构。以下公式均在 $(t,f\gamma)$ 坐标下。先看有限处。对 $j\ge1$ 记 $H_j$ 为算术 Frobenius 第 $j$ 次方所在惯性陪集的归一化平移 Haar 概率，经 $f$ 推前。对任一 Borel 集 $V$，令 $V_s=\{g:(s,g)\in V\}$。若 $(0,1)\notin V$，原始几何完备化的测度满足

$$
 \begin{aligned}
 (t,f\gamma)_*\mu_{B,p}(V)
 =\log p\left\{\vphantom{\sum_{j\ge1}}
  \int_{-1}^\infty \operatorname{Haar}_{f(I_v^r)}(V_0)\,dr
  +\sum_{j\ge1}\left[H_j(V_{j\log p})
  +p^{-j}(\operatorname{inv}_*H_j)(V_{-j\log p})\right]\right\}.
 \end{aligned}
$$

[TimeZero](Gaussian/TimeZero.lean) 先降到时间零方向全不连通的商，从原库分歧积分得到首项。[ProjectionLaws](Gaussian/ProjectionLaws.lean) 对正、负、零三个部分施加同一观测。[LocalMass](Gaussian/LocalMass.lean) 的 `finite_measure_formula` 把整数支集上的各部分合成单个等式，允许无穷值。零时刻推前可能把原有质量压到单位元，不能任意略去 $V$ 的排除条件。

对无穷处，$c$ 表示在重建的代数处的复共轭。任意完备化的推前测度在全部 Borel 集上是

$$
 \frac{dt}{2|1-e^{-t}|}\,\delta_{1}
   +\frac{dt}{2(1+e^{-t})}\,\delta_{f(c)}.
$$

相撞时两项相加。零点处密度的赋值不改变 Lebesgue 积分。证明用两个颜色的分离、正时间比例 $(1\pm e^{-|t|})/2$、反演权重及原点无原子，见 [ArchDensities](Gaussian/ArchDensities.lean)、[ArchTime](Gaussian/ArchTime.lean) 与 [InfiniteMass](Gaussian/InfiniteMass.lean)。

**与另一理论的关系。** 对任一共同有限 Galois 商和同一代数处，两式逐项给出卷 I 的接触测度。陪集不依赖 Frobenius 提升。过滤经限制映射取像，无穷处相撞的处理与卷 I 一致。这给出整个算术商上穿孔测度的比较，R3 解释其唯一性。它不识别两边时间与 Galois 的共同核内部的测度。

## R3 · 相容有限层决定什么

取全体 Lie 商层，或在原库 `HasReadings` 成立时取全体有限算术层。后者的时间方向仍为实数。对原始 `Base` 该输入来自 `ground.readings`。[GroupLimit](Gaussian/GroupLimit.lean) 与 [FilteredLimit](Gaussian/FilteredLimit.lean) 证明由所有投影指定的唯一拓扑群同构

$$
 Z\simeq\varprojlim_i Z_i^{\mathrm{Lie}},
 \qquad \mathbf R\times\Gamma_{\mathbf Q}\simeq
      \varprojlim_i Z_i^{\mathrm{fin}}.
$$

同一同构同时识别所有点的周期群、所有有限处和所有实分歧参数。相容性使用实际限制箭头。给定一族相容元素，先在一层固定时间，再在紧的时间纤维上对全部约束使用有限交性质。有向性保证任意有限张图能上升到同一层。对闭子集也可这样提升，因此限制到周期群和紧的过滤子群仍然满射。有限塔的共同核为 $\ker t\cap\ker\gamma$，不能从这一塔恢复被消掉的元素。

[Punctured](Gaussian/Punctured.lean)、[TowerBasis](Gaussian/TowerBasis.lean) 与 [TowerMeasure](Gaussian/TowerMeasure.lean) 给出测度的唯一性。避开单位元的开柱集构成决定族。紧性与闭集提升把开集问题化到单层，第二可数性允许取可数覆盖，有限交可在共同上层检验。候选测度需在单位元上取零。[MeasuredLimit](Gaussian/MeasuredLimit.lean) 的 `lie_measures` 恢复原始几何完备化的全部测度，`finite_measures` 恢复向时间与 Galois 商推前后再删去单位元的测度，`arithmetic_measures` 将其与真实商处的完备化测度识别。这些结论包括无穷位，不要求候选测度有有限总质量。

原始测度在避开单位元的紧集上有限，这来自分解定理与投影的固有性。唯一性证明通过决定族把这个局部控制传给候选测度。仅有总质量无穷的两个任意测度在某些大集合上相等，并不够用。

## R4 · 原始行和周期几何点的识别

令 $R$ 是 $N$ 的一个实现，$\phi$ 是基本算子的表示。设 $u$ 是实现曲线的一行。记 $P_u=\operatorname{val}_u\circ R.\mathrm{ext}$。以下求值条件只使用算子图、常数和整元

$$
 \mathrm{Evaluates}(u,x)\quad\Longleftrightarrow\quad
 \forall b\in\mathrm{entire}(L),\quad
 P_u(\operatorname{graph}\phi(b))
   =P_u(\operatorname{graph}\phi(x.z(b))).
$$

这里 $x.z(b)$ 经常数嵌入解释。它的定义未使用群的相等、代数处标记或返回概率。

**定理。** 给定 Gaussian 原库任意 `AbelianMotives.Base`、其覆盖的任意真正表示和素数 $p$，对 `curveLaw` 的几乎每条行，有唯一的 $x$ 满足上述求值条件。此点在 $p$ 之上，且

$$
 \operatorname{Stab}_{R.\mathrm{curve}}(u)=D_x,\qquad
 \forall v,\quad \mathrm{Realizes}(u,p,v)
   \ \Longleftrightarrow\ \mathrm{Carries}(D_x,p,v).
$$

见 [ExactRow](Gaussian/ExactRow.lean) 的 `base_exact_evaluation`、[RowSpecial](Gaussian/RowSpecial.lean) 的 `periodic_evaluation` 以及 [EvaluatedMark](Gaussian/EvaluatedMark.lean)。更一般的 `exact_evaluation` 只要求原库的 `Spread` 和 `CoversGal` 等所列输入。`Base.ground.large`、`Base.spread` 和从 `tied.isMatch` 推出的 `CoversGal` 逐项供给这些输入。这里的 `Spread` 控制从下层经 `R.ext` 提升的素数测度，与任意另给的 `Base.zones` 需分开考虑。证明显式量化了基底自带的 `Sheaves` 和 `Places`，避免将它们与默认实例混用。

### 证明与依赖

1. 由算子专门化的存在定理，把 $P_u$ 写成赋值域中的专门化 $z$。整元条件等价于 $z$ 经由 $x.z$ 因子化。实现曲线的每个周期保持算子图求值，由此稳定 $z$。有非平凡周期时，Gaussian 全局曲线的处存在定理给出 $x$，常数嵌入的单射性给出唯一性与 $\operatorname{Stab}(u)\le D_x$。原库概率律上几乎处处有正周期。原先的返回重建给出非平凡 Galois 标记元素。其固定处唯一，迫使 $x$ 的素数与代数处匹配。这一步没有使用反向包含。

2. 定义 `FieldPeriod`，要求同一个 $\sigma$ 固定所有原覆盖子空间 $B$ 的评价，即
   $P_u(N.\mathrm{act}(\sigma)B)=P_u(B)$。若 $\sigma\in D_x$，恒等与 $\sigma$ 给出的两个线性域嵌入拉回 $P_u$ 后，对于同一专门化的整元有同一求值。搬到 $\mathrm{lin}(L)$ 后，全体算子的表示是满的，故可用原库 `Special.IsPoint.point_unique` 识别这两个点。在原覆盖上的全体子空间都得到相等。见 [GeometricPeriods](Gaussian/GeometricPeriods.lean)。这给出 $D_x$ 的每个元素都是域周期，但实现曲线一般还允许更大的代数。

3. 为处理更大的代数，先沿部分复制滤子转移任意可数族测试的联合分布。[CopyMoments](Gaussian/CopyMoments.lean) 将交的秩写成距离和常数的组合，移动场所指标使有限个张量因子相互独立，将乘积矩归为单次测试。可数完备性让同一复制同时保留所有这些矩。[CopyLaw](Gaussian/CopyLaw.lean) 用紧乘积上的坐标代数分离点，推出距离向量在全部 Borel 集上的分布相等。单个期望的相等不自动给出此结论。

4. 固定紧集 $S\subset Z$ 和一个实现代数中的测试 $X$。连续性和紧性将 $S$ 中存在一个精确周期化成可数稠密集上存在任意精度的近似周期。[CopyPeriods](Gaussian/CopyPeriods.lean) 使用联合分布和 `eventually_tr`，把该事件的概率转回原域中的某个测试 $Y$。复制可随 $S,X,p$ 改变，并未选出全局逆同态。

5. [FieldPeriods](Gaussian/FieldPeriods.lean) 使用乘积子空间把任意两个周期条件合起来。若 $S$ 中没有同时固定全部实现测试的元素，紧性保证已有有限个测试使之失败。由原库对有向开集并的测度估计及上一步，可得

$$
 \Pr[S\ \text{中没有整行周期}]
 \ \le\ \Pr[S\ \text{中没有原域周期}].
$$

   反向包含逐点成立。两事件于是几乎处处相等。取可数拓扑基中闭包紧的那些集合，若某个域周期不在稳定子内，闭性给出一个包含它并避开稳定子的紧基闭包，矛盾。这里先取得一个共同的满测集，再量化所有群元素，没有对不可数多个零集取并。`Spread.ord_eq` 将这条结论转到实际 `curveLaw`。合并两个方向即得群的相等。

6. [RowLayers](Gaussian/RowLayers.lean) 对任一实际限制层，用哪些域元能在行上取有限值来识别下层点。任意一组层共同给出唯一相容点族。全体 Lie 层的读数恰好确定原点。有限算术层的读数相等当且仅当两点相差一个时间零且 Galois 像为单位的元素。这里使用 `HasReadings`，对 `Base` 来自其 `ground`。

### 反向核查

* `ExactEvaluation` 的结论中出现了稳定子相等。前提中的 `Evaluates` 只检查整元求值，`FieldPeriod` 只检查原域。第 3 至 5 步排除了把共同核遗漏的风险。
* 单行测度 `R.curve.κ u` 与几何完备化测度 $B.\mathrm{measure}$ 是两个定义。相同的稳定子、支集和重建标记没有证明归一化的单行测度等于完备化测度。[M3 的双向界](Measured.zh.md) 仍适用于前者，R2 的精确等式适用于后者。
* 对每个固定表示和素数得到一个满测集。层的识别在给定求值后逐点成立。未宣称存在跨越所有可能表示的共同满测集，也未断言原始行空间与几何点空间之间是一一对应。
* 此处仍未用 `Mx` 识别独立标记。仅保留 `Tied` 而重标记的反例不能推翻完整 `Base` 上的一致性。同样，R1 中的满同态并不提供全局朗兰兹群中局部嵌入的同时共轭。
