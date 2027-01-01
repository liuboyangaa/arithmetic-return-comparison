# 从剩余次数一的素处到全体数域的特征标

这里有两个源接口。第一个是固定 Θ 的覆盖与几何素点。第二个是 Gaussian 项目末端的 `LocalLanglandsTheory.Datum`。两者的 Frobenius 方向、测试和输入定理不同。以下分别说明在什么条件下可以作出比较。

## C1　次数一的迹决定全部可实现谱

设 Θ 是原库的 `Theta`，底层满足原库的 `World` 和 `Integers.Large` 条件。固定数域 E。对两个由 Θ 表示的有限素处多重集族 α、β，有

$$
\big(\text{除有限多个 }v\text{ 外，若 } f_v=1\text{，则 }\sum\alpha_v=\sum\beta_v\big)
\iff \alpha_v=\beta_v\quad\text{除有限多个 }v\text{ 外}.
$$

这里的 $f_v$ 指剩余次数。多重集保留重数。只比较一次迹，结论覆盖所有剩余次数。可实现性是必要的输入。若允许任意多重集数据，一次迹当然不能恢复它们。

1. [DegreeOne](Gaussian/DegreeOne.lean) 在开子群上使用原库的 Frobenius 稠密性。对于到紧群的连续同态，次数一测试已足够判定像落在闭集中。可以同时测试两个表示。
2. [TraceReadings](Gaussian/TraceReadings.lean) 将同一处所选的 Frobenius 换成所有合格选择，利用闭等值集得到两个迹在全群相等。在单位元处读出维数。
3. [SpectralRecovery](Gaussian/SpectralRecovery.lean) 把等式用在每个群元的每个幂上，得到所有幂和，再恢复特征多项式根的多重集。对两个由 Θ 表示的数据，先选取共同的可实现层。Lean 入口为 `Spectrum.represented_iff`。
4. [CommonCharacters](Gaussian/CommonCharacters.lean) 的 `absolute_match` 直接比较同一 Θ 上两个绝对覆盖的 `Labels`。实际有限维连续酉表示的迹函数在逐点加法、乘法下构成半环。次数一的迹记录是单射，两个记录的像都是由 Θ 决定的集合。于是有且仅有一个保记录的半环同构。

## C2　不必给开子群预先配对局部提升

令 N 是 Θ 上的覆盖，有 `PresentsCover` 给出的平移表示 α 和 `CoversGal` 给出的 γ。固定代数素处 b，上方的几何点带完整周期子群。标记返回是该群中时间为 $\log p$ 的元素。这里使用几何点的标记，独立的 Zones 标记仍须另验。

[FieldPoint](Gaussian/FieldPoint.lean) 将实际覆盖点沿域的图拉回。[PeriodPlace](Gaussian/PeriodPlace.lean) 的 `frobenius_iff_step` 对**每个**素数识别原库 Frobenius 与几何返回。这个命题没有删去小素数。以下的表示论判断需要删去有限集。

令 H 为绝对 Galois 群的任意开子群，写 $Z_H=\gamma^{-1}H$。记 $D_b$ 为 b 的分解群。对固定 H，在有限多个有理素数之外，b 上的任一标记返回属于 $Z_H$ 当且仅当 $D_b\le H$。证明选取核落在 $Z_H$ 内的李群商，同时消去该商中各支的零时周期，再用返回元的幂及投影的稠密性。见 [OpenReturns](Gaussian/OpenReturns.lean)。对任意固定酉表示，选择同一 b 的不同提升所给的迹也在有限集外一致。[BranchConjugacy](Gaussian/BranchConjugacy.lean) 对同一支的所有合格幂给出同一个共轭元。

把这些迹按满足 $D_b\le H$ 的支记成一张表，按删去有限个有理素数取等价类。[BranchDensity](Gaussian/BranchDensity.lean) 证明这张表区分 $Z_H$ 的全部正特征标。若两个呈现属于同一 Θ 的绝对覆盖，[CharacterDiagram](Gaussian/CharacterDiagram.lean) 的 `absolute_diagram` 得到**唯一的一族**保表同构。关键在于两个方向的域包含分别诱导像的包含，经内共轭校正使其在 Galois 群上对齐。[DiagramMaps](Gaussian/DiagramMaps.lean) 证明与开子群之间的限制和共轭相容，并证明复合律。此处允许非正规开子群。例外素数可以依赖 H 和具体表示，不曾交换“对每层”与“除去固定有限集”的次序。


## C3　直接使用最终参数接口

给定数域 K 的嵌入 ε，以及两个原库 `Datum` 对象 D、D′。令 $H_D$ 为 D 的群中 Galois 投影逐点固定 ε(K) 的子群。取两个对象**各自**在 ε 上的 [Correspondence](Gaussian/Correspondence.lean)。这项输入只说

* 具有余有限 Satake 参数的酉等压和的参数可以由群表示读出。
* 每个有限维连续酉表示都读出这样的参数。
* 读出同一参数的表示在 $H_D$ 上迹相同。

`of_laws` 从原库 `Laws` 的 par、aut、good、unique 四项推出这些条件。尚未由此推出任意原始几何都具有一套满足条件的数据。

**定理。** 存在且仅存在一个正特征标半环同构，保留下述全部测试的迹记录。它保秩、对偶、外幂、对称幂，并与相容嵌入给出的限制、Galois 换标相容。在有相同的上述输入时，对所有数域同时成立。

取 K 的有限素处 v、其上的代数素理想 P、固定 ε(K) 的 σ、自然数 m 和任意 $c\in SU(2)$。按原文要求 σ 在 P 相对 $N(v)$ 的次数为 $-m$。选择把 D 的基准素理想拉回 P 的 x，代入原始的 `D.loc p x σ c`，记录迹。等号表示除有限多个 v 外，**所有**这些变量同时满足等式，包括 $m=0$。见 [ParameterTests](Gaussian/ParameterTests.lean) 和 [AllLifts](Gaussian/AllLifts.lean)。

证明先把子群表示延拓为定义在全群的矩阵值函数，在子群上满足原库 `IsRep`。[RawWeil](Gaussian/RawWeil.lean) 保证测试落在子群中。记录恰等于一族 Satake 参数的全体幂和，当且仅当满足余有限的 `Unr`。于是两个记录映射均为单射，像相同，从而得到 [LawsComparison](Gaussian/LawsComparison.lean) 的唯一同构。它匹配两个矩阵表示，当且仅当两者有共同的可实现参数。再对测试取幂，恢复每次测试的完整谱，得到 [LambdaCompatibility](Gaussian/LambdaCompatibility.lean)。限制时负次数要乘相对剩余次数，见 [RestrictTests](Gaussian/RestrictTests.lean)。换标使用同一 Galois 元的任意提升，见 [MoveParameters](Gaussian/MoveParameters.lean)。

## C4　处理未返回的支和全部循环

对另一数域嵌入 η 上的特征标 u，把它在子群外延为零，写作 $u^0$。给定有限族 $g_i,g'_i$，只要求每对的 Galois 像相同。余有限地，在上述任意测试给出的 $z,z'$ 上，对匹配的 $u,u'$ 有

$$
 u^0(g_i z^j g_i^{-1})=(u')^0(g'_i (z')^j(g'_i)^{-1})\qquad(\forall i,\; j\ge 0).
$$

关键是 [ChangeDegree](Gaussian/ChangeDegree.lean) 的 `Test.retarget`。只要 σ 固定新嵌入的数域，原来的 P、σ、c 就可用于新域。先把剩余幂写成有理素数的幂，再用新域剩余次数的整除性求出新的 m。若不固定，相应两项同为零。这样可在无需逐个幂扩大例外集的情形下得到 [OpenTests](Gaussian/OpenTests.lean) 与 [SheetTables](Gaussian/SheetTables.lean)。

[OrbitFormulas](Gaussian/OrbitFormulas.lean) 据此比较由 Galois 置换和此表给出的任意共同公式，包括固定支之和及循环之积。该推论需两侧公式已经由特征标实现。它没有从迹表单独构造所有张量诱导函子。

## 反向检查和界限

* C1 和 C2 在同一 Θ 上使用绝对性，不包含任意两条曲线可放到同一 Θ 的结论。
* C3 和 C4 不要求共同 Θ。它们需要核对两侧的自守参数确实落在同一原始接口中。仅有两个形式相似的群或各自的 Frobenius 稠密性不足以推出共同的像。
* 特征标留下了表示的同构类，未给出态射、张量约束和纤维函子。单凭这些半环定理不能援用 Tannaka 重建得出群同构。更不能由余有限测试直接读出每个坏处的指定局部嵌入。
