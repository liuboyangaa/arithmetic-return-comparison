# 有限组整数列何时决定整套标记

## 定理与原始输入

这一节比较同一 Gaussian 世界里的两个标记。新的等价关系可以避开逐个指定代数数的配对、给定的矩阵表示、给定的超滤以及给定的扩张。它也揭示了用这条路线证明无条件首次返回定理的逻辑代价。

固定一个有 Sheaves 和 Places 的世界 $L$，标记 $A,B:\mathrm{Zones}(L)$，以及 [原文的矩阵规则](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/UltraMatrices.lean#L9-L31) $M:\mathrm{Mx}(A)$。对 $B$ **无需预设有矩阵规则**。每个整数列 $t:\mathbf N\to\mathbf Z$ 给出矩阵族
$$
 J(t)_D=t(D)\,I_{D^2}.
$$
只使用按原文 Big.Admissible 可容许的这种矩阵族。以下“有限”指列的条数，每条列本身是无限的。没有声称给出了有限时间的判定算法。

[有限测试条件](Gaussian/RelativeTests.lean) $\mathcal T(A,B)$ 要求，对每个有限组 $S$，存在

* 一个共同扩张 $e:L\to P$，可依赖于 $S$。
* 提升标记 $e_*A,e_*B$ 上的两个矩阵规则 $M_S,N_S$，可以重新选，也无需在不同测试之间相容。
* 一个非零的 $P$ 上单位到单位的线性映射 $u$，存在某个除子 $D_0$ 使 $u$ 满足原文的 $\mathrm{Mor}(0,D_0)$，且
$$
 N_S(J(t))u=u M_S(J(t))\qquad(t\in S).
$$

同一个 $u$ 对该组全部列有效。无统一的高度界、正秩下界、可逆性或不同组间的粘合要求。两侧算子之间也无交换性要求。这个条件只使用矩阵规则的存在和整数算子的作用，没有首次返回、覆盖比较或 Galois 共轭元作为输入。

**定理 1**　下列三条等价。

1. $\mathcal T(A,B)$。
2. 存在一个 $\sigma\in\Gamma_{\mathbf Q}$，使两个标记在所有有理纤维的权重几乎处处相等，且在对应加权测度下，$B$ 的绝对素位几乎处处为 $A$ 的绝对素位经 $\sigma$ 的像。这包括无穷处。精确定义见 [SameReadings](Gaussian/Readings.lean)。
3. 在原来的 $L$ 上存在 $N:\mathrm{Mx}(B)$，其超滤和站点集与给定的 $M$ 相同，作用在**每个有理系数矩阵族**上都与 $M$ 相同。矩阵无需是标量阵。此处甚至能令未被公理约束的不可容许有理族上的函数值一致，但定理的测试和几何意义只依赖可容许族。

见 [integer_iff 与 fixed_iff](Gaussian/IntegerEquivalence.lean)。由于 $M$ 任取，任给一个源规则都能实现第 3 条。第 1 条有意允许更换目标规则，下文证明这一点不可随意省掉。

**定理 2**　若两标记都满足同一曲线和同一 $\gamma$ 的 [Tied](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/BaseHypothesis.lean#L12-L17)，则以上条件等价于第 2 条中径取 $\sigma=1$。还等价于可取 $N$ 使 $N.\mathrm{op}=M.\mathrm{op}$ 在**所有**矩阵族上一致。若 $A$ 来自一个已知精确的 [Base](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/BaseHypothesis.lean#L24-L47)，则
$$
\mathcal T(A,B)\quad\Longleftrightarrow\quad
\operatorname{ArchAgreement}(A,B)\ \wedge\ E(B).
$$

$E(B)$ 是所有有限素数上的有理权重匹配及全部首次返回稳定性，定义见 [独立标记](IndependentTests.zh.md)。无穷处的要求是权重及加权标记本身相同。此处没有从有限素数的条件推断无穷处一致。见 [tied_integer、same_operation 和 exact_iff](Gaussian/TiedEquivalence.lean)。

## 整数测试如何迫使代数数对齐

**第一步，任意非零受控交织映射已经足够。** 设 $u\ne0$ 同时满足到 $U,V$ 的两个 Mor 界。对 $(u,u)$ 使用原文的度数不等式。其像是 $u$ 的像的对角嵌入，在直和度量下按 $U\wedge V$ 计算。核和像在零扭曲下的度数非正，且像的秩严格正。因此
$$
0\leq\deg(U\wedge V).
$$
见 [meet_nonneg](Gaussian/ScalarBound.lean)。现令 $X=M(x^{D^2}I)$ 和 $Y=N(y^{D^2}I)$，$x,y$ 非零。若 $Yu=uX$，则 $YuX^{-1}=u$。令 $H=A(\ell_x)-B(\ell_y)$，$\ell_x(v)=\log|x|_v$。由原文 Mor 乘法和加常量法则，若起初有界 $D_0$，则任意 $m$ 都有界 $D_0-mH$。对这两个界取交便有
$$
0\leq\deg D_0-m\deg(H\vee0).
$$
令 $m$ 任意大得 $\deg(H\vee0)=0$，正是前面定义的算子畸变为零。见 [迭代](Gaussian/ScalarIterate.lean) 和 [no_distortion](Gaussian/ScalarSpectra.lean)。这里只用了同一个非零映射可反复作用，从未把它消去或求逆。

**第二步，把代数整数的共轭信息放入有限组普通整数列。** 对代数整数 $z$，在逐项运算的序列环中构造
$$
P_z(T)_D=\prod_{w\in\Gamma_{\mathbf Q} z}(T-w^{D^2}).
$$
乘积按互异共轭元取。即便某个时刻根发生碰撞，乘积仍保留各个因子。所有系数逐项为代数整数且为全 Galois 群固定，故为整数。每个系数列都落在一个固定数域并满足原始增长条件。详见 [序列环](Gaussian/ScalarSequences.lean)、[可容许性](Gaussian/ScalarSizes.lean)、[表示](Gaussian/ScalarHom.lean) 和 [整数性](Gaussian/IntegralPacket.lean)。这样做避免将原文仅在可容许矩阵上给出的乘加律扩充到任意矩阵。

假定一个非零 $u$ 交织这些系数。用目标侧系数的左乘作用和源侧 $X=M(z^{D^2}I)$ 的右乘作用代入多项式。这两个作用总是交换。每个系数在 $u$ 上可换边，因此代入结果为 $u$ 乘源侧的 $P_z(X)=0$。按一次因子分解，必有某个因子将某个非零中间结果送到零。受控映射构成子环，故该中间结果 $v$ 仍受控，给出
$$
 N((\sigma z)^{D^2}I)v=vM(z^{D^2}I)
$$
对某个 $\sigma$ 成立。无需同一侧的算子在另一侧作用下保持特征分解，也不使用特征值互异。见 [transfer](Gaussian/ScalarSylvester.lean)、[root_acts](Gaussian/ScalarFactors.lean)、[root_intertwines](Gaussian/IntegerSamples.lean)。

任意非零 $x$，取非零整数 $m$ 使 $mx$ 整，同时测试 $P_{mx},P_m$ 的系数。两者得到的共轭元可以不同，因为 $m$ 被所有共轭元固定。利用畸变的乘法次可加性和取逆不变性，得到某个 $\sigma$ 使 $x$ 的畸变为零。[tests_for](Gaussian/IntegralSpectrum.lean) 的有限组只依赖 $x$，甚至不依赖世界、标记和矩阵规则。

**第三步，从任意多套扩张下降到同一共轭元。** 共轭标量的畸变等于绝对除子差的度数的一半。扩张保这个度数。因此可先在每个 $x$ 自己的测试世界中找到零畸变，再把零畸变转到空测试给出的一对固定规则上。用 [单标量压缩与紧性](Gaussian/SingleGap.lean) 同时对齐整个代数闭包，随后把除子等式按零度距离下降到原世界。[global_cost](Gaussian/RelativeTests.lean) 和 [DescendingReadings](Gaussian/DescendingReadings.lean) 从正部及其倒数恢复权重和绝对素位。这里没有从各层任取不相容的解再声称得到极限。

**第四步，构造反向矩阵规则。** 对第 2 条的 $\sigma$，令 $N(a)=M(\sigma^{-1}a)$，对矩阵逐项作用。权重及标记的匹配把所有简单函数的两套除子界对应到零度距离内，含正负号与无穷处。利用 gln 的 [mor_same](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/BaseExistence/MorphismsToTwists.lean#L75-L87) 转移 Mor 界。对角投影固定，故秩公理沿用原超滤。有理矩阵逐项固定。这构造了目标规则，而非预设它。详见 [MarkedSizes](Gaussian/MarkedSizes.lean)、[ConjugateMatrices](Gaussian/ConjugateMatrices.lean) 和 [TransportRule](Gaussian/TransportRule.lean)。反过来，固定有理矩阵后取恒等交织映射即可。

有两个 Tied 时，[投影唯一性](Gaussian/ScalarProjection.lean) 迫使共轭元为一。对精确参考模型，两个标记若都精确，首次返回的唯一读数使有限素位的标记几乎处处一致。逆向由同时对齐转移稳定性，得定理 2。

## 两种不同的失败

* [固定矩阵规则的反例](Gaussian/MovingOverlap.lean) 从任意 $M$ 出发，保持标记完全不变。对 $r(D)\le D$、$r(D)\to\infty$、$r(D)^2/D^2\to1$，将小矩阵嵌入较大矩阵的左上角，其余位置补零。[秩极限](Gaussian/SampleRanks.lean) 表明补零后的单位矩阵给出一个满秩幂等元，故仍为单位。归一化大小和秩满足原始公理，得到新的 [Mx](Gaussian/SampleRule.lean)。先向下取最近偶数，再对得到的规则向下取最近奇数。整数列 $1_{2\mid D}$ 在这两套规则中分别作用为一和零。因而没有非零交织映射，即便拉到任意同一扩张也不行。只要重选一次取样就可以消除这个障碍。全部除子读数和所有同名标量的零畸变始终保持。
* [改变标记的反例与有限障碍](Gaussian/IntegerWitnesses.lean) 对每个 $p\ge5$ 由先前的惯性改标得到保留有理纤维及 Tied、却不满足 $\mathcal T$ 的例子。存在同一个有限组，排除**一切**共同扩张和两边可选的全部规则及非零受控交织映射。这种否定比固定表示的失败强。若没有可选规则，排除命题也可能真空成立。现有例子没有证明改标一侧有 Mx。因此它仍然只是弱标记的反例。

## 原文能给到哪一步

[integer_reference](Gaussian/IntegerReference.lean) 允许另一套算术系统只匹配自己的 [Fits](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/BaseExistence/ZonesOfMatrices.lean#L14-L31)。若固定提升规则与另一侧规则满足 [Overlap](Gaussian/IntegerCriterion.lean)，那么连余有限的有理素因子前提也可以推出，得到原 Base 的精确性和 RationalFrame。[from_trials](Gaussian/IntegerTrials.lean) 允许算术系统依测试变化，此时使用 [Trial](Gaussian/FiniteTrials.lean) 自带的有理素因子条件。两条都没有直接假设原标记满足 Fits。

[absolute_test](Gaussian/IntegerModels.lean) 给出有精确参考和矩阵规则的绝对实例。[原始模型存在假设](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/BaseHypothesis.lean#L24-L47) 只要求 Base 非空。对任意独立 Base，原文给出的 Mx 约束自身的乘加、秩、站点和 Mor 界。它并没有直接给出与另一算术系统在整数列上的共同交织映射。由定理 2 可知，若在已有精确参考时把可变表示测试当作假设，就已带入全部首次返回结论和无穷处的一致性。必须另作独立推导。这里也没有把 Gaussian 世界上的矩阵规则认作 ATC 的原生输入，更没有得到两个几何对象的无条件等价或不等价。
