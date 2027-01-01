# 单个数域上的刚性与同时延拓

本文聚焦一个此前没有解决的量词问题。给定两个全局群的一个开子群上的同构，能否延拓它本身？若各层分别能延拓，能否选同一个全局同构？证明见 [单域刚性](Gaussian/SingleField.lean)、[延拓判据](Gaussian/FieldExtension.lean)、[任意族](Gaussian/SimultaneousExtension.lean) 与 [有向族](Gaussian/TowerExtension.lean)。

## 对象与假设

取 gln 的两个 `LocalLanglandsTheory.Datum`，记其群为 $Z,Z'$。固定同一个满足 `IsWeil` 的 $W$ 及连续群同态 $p:Z\to W$、$p':Z'\to W$。对数域嵌入 $i:K\to\overline{\mathbf Q}$ 记 $H_i,H'_i$ 为 Galois 像逐点固定 $i(K)$ 的开子群。允许非正规数域。用 $T$ 把 $Z'$ 写成带标准实时间的 $\mathbf R\times B$，其中 $B$ 是 gln 的可度量紧群。记 $D_B$ 为 $B^0$ 的交换子群的闭包。

以下是 [single_field_unique](Gaussian/SingleField.lean) 的输入。

* $p'$ 与指定 Galois 映射相容，并满足 [KilledBelow](Gaussian/FieldKernel.lean) 中所用的单向条件。每个核元素必须落在每个数域开子群的交换子群闭包中。
* 紧因子的 Galois 投影满射且核连通。要求 gln 的 `Hilbert B` 和 `Separated (Der B)`。对原始 Weil 商，前者可推出。后者的内容是相应中心同源核平凡，不能从名称理解为拓扑 Hausdorff 性。详见 [校准条件](OneModel.zh.md)。
* 两侧仅在 $i$ 处满足 `Datum.Laws`。这一版证明中用到自守存在、表示唯一性和好素位公式。
* 指定 $a,b:H_i\simeq H'_i$ 为拓扑群同构。两者都严格交换投影到 $W$ 的图。两者都按 [FieldLabels](Gaussian/FieldLabels.lean) 保存目标紧因子的不可约标签。具体说，把目标开子群的紧因子表示延为实时间上平凡的表示。若该表示附着于 $Y$，沿给定同构拉回的矩阵在 $H_i$ 上必须等于一个附着于同一 $Y$ 的源表示。量词只沿拉回方向。

结论是存在 **同一个** $y\in\ker p'$，使对所有 $x\in H_i$ 有
$$ b(x)=y a(x)y^{-1}. $$
该定理不需要先给定全局比较，也不假设两侧表示逐点相等。若 $Z'$ 来自 `MainStatements₂.Langlands`，见 [direct_single_field](Gaussian/DirectField.lean)。这里的 `Datum.Laws` 与 `Langlands.Laws` 是不同定义。

## 为什么一个共轭元就够

1. [FieldClasses](Gaussian/FieldClasses.lean) 对每个不可约紧表示取一个自守标签。两次拉回有相同的余有限无分歧数据，故在源开子群上处处等迹。紧群的不可约特征分离共轭类。由此 $ba^{-1}$ 在紧投影上逐元素保共轭类。此时共轭元仍可能随元素而变。
2. $ba^{-1}$ 保持 $p'$，故它的每个偏差落在 $\ker p'$。核判据给出实时间为零及紧坐标落在 $D_B$。时间直线的紧投影本应与单位元共轭，因而平凡。于是得到紧开子群上的实际自同构。
3. [OpenFields](Gaussian/OpenFields.lean) 将紧群保类自同构定理用于 $\gamma^{-1}(U)$，其中 $U$ 是绝对 Galois 群的开子群。关键是证明所需的 Galois 群性质、Hilbert 条件和中心分离条件传到开子群。特别地，[OpenWreath](Gaussian/OpenWreath.lean) 处理了开子群的花环积条件。此步未把 $U$ 当成正规子群。
4. 该定理给出一个属于 $D_B$ 的共轭元。按实时间为零提升，它由核判据的反向蕴含落回 $\ker p'$。这一步负责把逐点共轭加强为一次共轭。

## 延拓的存在、自由度和相容性

现另给一个已经存在的全局有理比较 $f:Z\simeq Z'$，严格满足 $p'f=p$。同构 $a$ 能延拓为这样的比较并保持 [AllLabels](Gaussian/FieldExtension.lean) 当且仅当它保持 $W$ 和上述单域标签。证明将 $a$ 与 $f|_{H_i}$ 应用刚性定理，再用同一个 $y$ 共轭整个 $f$。反向由限制得到。`AllLabels` 在两个方向都量化，但只对两边具备 `Correspondence` 的数域作断言。

令 $N=\ker p'$，$C_i=N\cap C_{Z'}(H'_i)$。若固定一次满足要求的延拓 $g$，与它在 $H_i$ 上相同的延拓由 $C_i$ 作用得到，重复恰由 $C_{\mathbf Q}$ 引起。[ExtensionOrbit](Gaussian/ExtensionOrbit.lean) 给出作用的纤维及唯一性判据，需要相应的有理层律。当 $p'$ 满射且与 Galois 投影相容时，[FieldStabilizer](Gaussian/FieldStabilizer.lean) 的条件等价于 $Z(N)$ 中受 $W_i$ 固定的元素。任意两个提升相差核元素，所以这个中心上的作用不依赖提升。这里把商写成参数集，Lean 直接证明作用及相等判据。

任意一族已经指定的开子群同构存在一个同时延拓，当且仅当每个有限子族可同时延拓。定理采用 [Admissible](Gaussian/FiniteConstraints.lean) 的全局比较类，并假设两侧有理层的律。给有限子族的条件包含空族，因此隐含至少有一个全局比较。固定它后，其他选择由紧的核参数化。每个指定值是闭条件，有限交性质给出同一个参数。这里取交的是所有候选延拓的闭约束，不需要先从每层的某个选择拼接。

在非空且**按子群包含向上有向**的情形，已有一个全局比较并满足各层的律时，只须每层满足单域条件，且任何两个限制在交集上一致。证明取容纳给定有限族的一个大子群并延拓其上同构。数域增长通常使固定子群缩小。不能把域的合成直接当作这个大子群。对不满足该方向的图，仍应使用有限子族判据。

## 反向检查

* 只有逐层非空时，两个给定映射可能已经在交集上矛盾。有限交论证不会修复这样的矛盾。
* 这里比较的是拓扑群及指定的标签、Weil 投影。尚无推出所有局部 Weil–Deligne 同态在一个共轭下相等的步骤。
* 对 [ATC 第 X 篇单域讨论](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L1367-L1428)，必须单独给出同一嵌入的解释、核条件和不可约标签的实现。本文不能替代这项模型核查。
