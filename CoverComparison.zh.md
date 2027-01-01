# 有限覆盖、连通分支和同时返回

本篇把[投影刚性](Rigidity.zh.md)用于 Gaussian 原库的覆盖、扩域和部分嵌入。**对每个原库 `AbelianMotives.Base`，其底域之上的全部有限扩域，连同域上的嵌入、正规性和同一个返回在各层的作用，都能同时读成代数数域的数据。** 还可比较一整段无穷扩域。这里选用原库的有限性谓词与一类明确的态射。与张量曲线的联系经过共同的数域数据，见末节。

## 记号与假设

记 $G=\operatorname{Gal}(\overline{\mathbf Q}/\mathbf Q)$。固定原库的 $\Theta$ 和底域 $K=\Theta.\mathrm{field}$。覆盖 $N$ 的流群为 $Z$，时间映射为 $t$。写 $Z_t$ 表示时间零核，$Z^\circ$ 表示整个群的单位连通分支。取连续同态 $\gamma:Z\to G$。下列证明使用 Lean 的 `World`、`Integers.Large`，涉及 `TrueFrobenius` 的底空间带 `Sheaves` 和 `Places`。连通分支及全体有限层的结论还用 `HasReadings`。原库 `Base` 给出了所需结构。以下用 [具体结构上的总定理](Gaussian/Classification.lean) `base_classification` 和 [base_components](Gaussian/Components.lean) 检查这些输入，均无需假设指定覆盖绝对。

* 称 $\gamma$ 通过 [CoversGal](Gaussian/Cover.lean) 检验，如果对每个单位邻域 $V$，对除有限多个以外的素数 $p$，每个原库覆盖 Frobenius 元 $z$ 都满足 $\sigma^{-1}\gamma(z)\in V$，其中 $\sigma$ 是某个 $p$ 上的算术 Frobenius 提升。$\sigma$ 可以随 $z$ 变化，有限例外集可以随 $V$ 变化。
* [TrueFrobenius](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/NumberFields/Statement.lean#L10-L12) 是对乘积流 $\mathbf R\times G$ 的覆盖 $M$ 的原库条件。它用 `likely` 滤子，要求对同一点的全部首次周期用同一个 $\sigma$。下文记 $P=M.\mathrm{field}$。

## C1 · 单向检验和投影唯一性

只假设同一 $\Theta$ 上存在一个满足 TrueFrobenius 的 $M$。给任意 $N$ 和任意连续候选 $\delta:Z\to G$。对每个开子群 $U\le G$，在余有限多个素数上，选一个覆盖 Frobenius 元 $z$。只做如下检验

$$
\delta(z)\text{ 在 }G/U\text{ 上有不动点}
\quad\Longrightarrow\quad
U\text{ 含一个 }p\text{ 上的 Frobenius 提升}.
$$

这等价于 $\delta$ 通过 CoversGal。无需预设 $\delta$ 满射、逐层共轭或者 $N$ 已有一个匹配投影。可以按 $(U,p)$ 分别选择 $z$，没有计数不动点的要求。若已有通过检验的 $\gamma$，则通过检验的 $\delta$ 恰好由唯一 $a\in G$ 给出 $\delta(z)=a\gamma(z)a^{-1}$。对任意原库覆盖态射，两边投影也在拉回后唯一地整体共轭，见 [on_morphism](Gaussian/Cover.lean)。

**证明。** 先处理已有 $\gamma$ 的情形。在实现曲线上，CoversGal 与原库 Matches 等价。一个方向利用 [Samples](Gaussian/Sparse.lean)，固定有限层后，足够大的素数上有非零测度的一批点各有一个合适的首次返回。与几乎处处的长度和非分歧条件相交，得到一点，其全部首次返回在该层相同。反向用重建给出的首次返回见证，再用原库在李商上的最终共轭及算术 Frobenius 的共轭不变性。由此也得到从 CoversGal 到单向检验的方向。

反过来，[Observation](Gaussian/Observation.lean) 先经开正规核将不动点条件变成闭开条件。在固定商上足够大的素数处，覆盖 Frobenius 元的选择不影响该条件，算术 Frobenius 提升也一样。代入原库紧群 Chebotarev 定理，得到对每个 $z\in Z$，候选有不动点蕴含参考投影有不动点。

[Hits](Gaussian/Hits.lean) 给出反向蕴含。令 $Q=G/\mathrm{core}(U)$。用同一个检验的正规核版本，候选在 $Q$ 的值决定参考在 $Q$ 的值。参考投影满射，故这个从 $Q$ 的子集到 $Q$ 的满射在有限性下是全体上的置换。不动点条件给出在置换下向前不变的子集，因而也向后不变。对一个元素固定的任意有限组代数数，取它们稳定子的交作为开子群。紧性给出整个固定域的搬运，两向合用[定理 R1](Rigidity.zh.md) 即得唯一整体共轭。

最后，若 $N$ 上还没有参考投影，[Minimum](Gaussian/Minimum.lean) 把 $N$ 和 $M$ 拉到公共覆盖。单向检验沿限制上升，来自 $M$ 的投影提供参考。由共同共轭，限制到 $N$ 的核也限制为 $M$ 上的恒等元，故 $P\subseteq N.\mathrm{field}$。再把 $M$ 的投影拉回 $N$ 便可用前一段。由此同时得到

$$
P\subseteq N.\mathrm{field}
\iff
\exists\gamma,\ \mathrm{CoversGal}(N,\gamma).
$$

特别地，$P$ 与满足条件的表示 $M$ 无关。这里用了一处存在性。对原库每个 Base，由其 Tied 中的 Matches 和 [true_cover](Gaussian/TrueCover.lean)，取 $(t,\gamma)$ 的商就得到该存在性。这个商的满射性利用实时间方向被 $G$ 杀掉来校正时间。证明 TrueFrobenius 时再用周期提升和固定李商上的最终非分歧性。

## C2 · 连通核和无限层下降

有 Large 和 HasReadings 时，每个通过 CoversGal 检验的 $\gamma$ 满足

$$
\ker\gamma=Z^\circ .
$$

**证明。** 到全不连通群的连续映射杀掉单位分支。[Domination](Gaussian/Domination.lean) 处理反向。把原覆盖扩到饱和且满足 Spread 的环境，保持流群。扩大后的每个 Frobenius 仍是原来的 Frobenius，故保留检验。取上述乘积商，利用原库的 `exists_spread_ground` 得到同底域的算术数据，在扩大的环境取支配所给覆盖的绝对覆盖。先复合两次限制，再换同底域的表示，得到绝对层 $Y$、满射 $q:Y\to Z$ 和投影 $\gamma q$。在这一层使用原库的 [Stage.existence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Algebraicity/Main.lean#L11) 及 [galois_eq_one_iff](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FiniteCovers/Assembly/ArtinRepresentations.lean#L78)。若 $\gamma(z)=1$，将 $z$ 提升到 $Y$，提升元就在 $Y^\circ$ 内，故 $z\in Z^\circ$。这里没有把原覆盖本身当作绝对覆盖。

对每个子群 $H\le G$ 和每个全不连通的目标拓扑群 $T$，预合成是紧开拓扑下的同胚

$$
\operatorname{Hom}_{\mathrm{cts}}(H,T)
\simeq
\operatorname{Hom}_{\mathrm{cts}}(\gamma^{-1}(H),T).
$$

[Descent](Gaussian/Descent.lean) 用开商保证下降的连续性。对任意紧集，从时间零核内取紧提升，故逆映射在紧开拓扑下也连续。$H$ 可以有无限指标。这里没有把一般的连通李群目标纳入结论。

给定一个候选群到 $Z$ 的拓扑群同构和到 $G$ 的群同态，只要求代数数的点稳定子开，并检验 C1 的单向条件。[candidate_components](Gaussian/Components.lean) 推出候选同态的满射性和连通核。这消去了早期 [datum_comparison](Gaussian/Datum.lean) 中单列的核假设。**到 $Z$ 的同构本身仍须构造。** 这一步尚未识别两套全局朗兰兹群的连通部分、自守参数或全部局部嵌入。

## C3 · 全部有限层和一个完整的无限区间

取上述 $M$。此时另有与 C1 方向相反的包含判据

$$
N.\mathrm{field}\subseteq P \iff Z_t\ \text{全不连通}.
$$

若包含成立，$Z_t$ 是紧群 $G$ 的群商，因此全不连通。反之，把 $M$ 和 $N$ 拉到公共覆盖，取在 $M$ 上平凡的元。它时间为零且由 C2 属于公共流群的单位分支。其在 $Z$ 中的像投到时间零相位后必为单位元，时间为零故原像在 $Z$ 中也平凡。见 [Profinite](Gaussian/Profinite.lean) 与 [Components](Gaussian/Components.lean)。要点是这里检验 $Z_t$，C2 使用的却是整个 $Z$ 的单位分支。

定义 $A_M(F)$ 为 $P$ 内被 $\operatorname{Gal}(\overline{\mathbf Q}/F)$ 固定的子域。则

1. $F\mapsto A_M(F)$ 是 $\overline{\mathbf Q}/\mathbf Q$ 的全体中间域到 $[K,P]$ 的序同构。
2. **所有** 包含 $K$ 且满足原库 FiniteOver 的子域，都唯一来自有限次 $F$。反向也成立。对任意层，IsGaloisExt 恰好对应 IsGalois。
3. 商掉原库部分嵌入在定义域以外的取值差异，取固定 $K$ 且值落在指定目标层的限制。对任意 $F,D$，有逐态射双射
   $$
   \operatorname{Hom}_{\mathbf Q}(F,D)
     \simeq \operatorname{FieldArrow}_K(A_M(F),A_M(D)).
   $$
   它保持恒等态射与复合，故得到指定范畴的等价。这里的范畴表述由对象和态射定理直接给出。Lean 逐条证明了这些数据与定律。

**证明。** [Interval](Gaussian/Interval.lean) 将原库 Galois 对应和代数闭包上的无限 Galois 对应经同一个闭子群格接合。[Finite](Gaussian/Finite.lean) 对数域取固定群的开正规核，构造有限商。反向不能假定有限性见证已在 $P$ 内。[Classification](Gaussian/Classification.lean) 先取绝对覆盖，用原库 FiniteOver.exists_cover 把任意有限层放入一个时间零核有限的覆盖，再用上述极大性放入 $P$。公共覆盖上的时间零群之间的满射是开映射，有限商的开核给出 $G$ 中的开固定群。[Normal](Gaussian/Normal.lean) 用闭正规商得到正规扩张，反向由原库共轭性推出所有共轭保持该层。

[Arrows](Gaussian/Arrows.lean)、[Transport](Gaussian/Transport.lean) 和 [Embedding](Gaussian/Embedding.lean) 从实际的 PartialFieldEmb 延拓到顶层，再用共轭性写成 $G$ 元的作用。原库为右作用，向左作用转换时取逆。两个提升在源层一致当且仅当在 $F$ 上一致，且落入目标层当且仅当把 $F$ 送入 $D$。这给出双射及复合律，全程没有正规或有限假设。

换用另一个 $M'$ 时，[Coherence](Gaussian/Coherence.lean) 证明存在唯一 $a\in G$ 同时校正整个顶域上的时间零作用，且 $A_{M'}(aF)=A_M(F)$。两次校正按群乘法复合。故内在的是区间和比较的相容类，任意未校正的非正规子域名不一定逐个相同。

## C4 · 分歧、惯性与同一个返回元

取 $N$ 的实现 $R$ 和通过检验的 $\gamma$。上述 $M$ 取为 $(t,\gamma)$ 之商。对每个素数 $p$，在原库曲线权重下几乎处处，重建出唯一绝对处所 $v\mid p$。对同一好点 $x$，同时有以下结论。

取任意整数 $n$，任意一族中间域 $F_i$ 及两族嵌入 $f_i,g_i:F_i\to\overline{\mathbf Q}$。它们依 C3 对应 [Sheets](Gaussian/Sheets.lean) 中的实际几何嵌入。以下两条等价。

* 存在一个 $z\in\mathrm{stab}(x)$，时间 $n\log p$，把全部 $f_i$ 对应的嵌入同时送到 $g_i$ 对应的嵌入。
* 存在一个 $a\in\mathrm{Frob}_v^{\,n}I_v$，使每个 $g_i=a\circ f_i$。

族的指标属于 Lean 的 `Type`，可以无限。取 $n=0$ 即得惯性作用。证明由 C3 的作用公式及 [gaussian_return](Gaussian/Main.lean) 的整个分次群等式双向提升，见 [Joint](Gaussian/Joint.lean)。同一好点的选取先于所有族的量词，未对不可数族求几乎处处事件的交。

[FirstTest](Gaussian/FirstTest.lean) 给出反向校验。固定 $v\mid p$，仅在每个有限 Galois 域上检测从包含嵌入出发的首次返回可达集，要求它恰为该域上全部 $v$-Frobenius 提升的限制。不同层可有不同见证。两边首次切片都是紧集，有限 Galois 商分离紧集外的点，故两切片相等。由首次切片重建整个分次群，再得任意族的同时返回。这也给出了对独立标记的充要检验 [stable_test](Gaussian/FirstTest.lean)，其中另需该标记的素数权与实现的权几乎处处相同。

## 反向核查和适用界限

* C1 只需一个地方有算术表示。不能删去存在性后直接拿未知投影作满射参考。C2 里所用的实现和绝对支配经过原库构造，未假设目标同构或目标核等式。
* C3 是原库子域及上述嵌入的分类。它没有断言所有可能意义的有限几何态射都由这些对象表示。无限层的满性限于 $[K,P]$。不同底对象之间也没有预设公共覆盖。
* 在[张量曲线的点定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26365) 所用的同一算术闭包、时间和 Frobenius 方向下，C4 的算术侧给出共同的同时作用数据。这里直接形式化的是 Gaussian 一侧及数域侧。张量曲线到这些数据的解释沿用论文，尚未将两套原始几何范畴在 Lean 内等同。
* 可达集相同并不决定每个返回元的概率，重建的 $v$ 也未自动等于事先独立指定的标记。检验后两项需要新的测度和标记论证。[弱标记反例](Rigidity.zh.md) 只排除了从 Tied 单独作这种推论。
