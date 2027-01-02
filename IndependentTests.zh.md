# 独立标记的首次返回和一个标量判据

## 结论

在 Gaussian 的原始 `Spread`、`Tied` 与相应实现数据下，取一个标记 $A$、一个实现 $R$、原有 Galois 投影 $\gamma$。令 $E(A)$ 表示对每个素数 $p$ 同时成立的两个性质。

* $A$ 的有理素因子与曲线的阶函数几乎处处相同。
* 对 `placesOver A.primes p` 几乎所有 $x$，**每个**由 $A$ 在 $x$ 选出的绝对素位 $v$，及**每个**固定 $x$ 且时间为 $\log p$ 的 $z$，都有 $v.\mathrm{IsFrob}(\gamma z)$。

这里的全称量词在几乎处处量词里面。只选一个首次返回、只比较闭轨道长度、或只读出所有惯性共轭生成的闭正规子群，均会丢失信息。[精确定义](Gaussian/Curve.lean) 与 [全素数条件](Gaussian/FiniteFit.lean) 包括 2、3。

**定理一**　若在某个扩张 $f$ 上，有一套原文的 `Grand.Arith` 数据 $G$，并且提升的 $A$ 满足 `Fits G.W (zonesMap A f)`，则 $E(A)$ 成立。对同一 $G$ 上所有相容的提升标记 $B$，结论也成立，全部使用原来的 $\gamma$。只要求 $A$ 带有 `Tied`。在原始 `Base` 上见 [independent_base](Gaussian/IndependentFields.lean)。

**定理二**　只用标记的标量除子和原始算术试验，可以得到下列等价链。

$$
\mathrm{ScalarFit}(A)\ \Longleftrightarrow\
\mathrm{FiniteFit}(A)\ \Longleftrightarrow\
\mathrm{RationalFrame}(A)\ \wedge\ E(A).
$$

它允许每次试验使用不同的扩张、算术系统、标记和 Galois 自同构。成立时，任取一套试验系统，存在一个重标记，同时使所有非零代数数的有限处距离精确为零。见 [有限试验](Gaussian/FiniteFit.lean)、[标量试验](Gaussian/ScalarFit.lean)。

## 输入究竟要求什么

[Trial](Gaussian/FiniteTrials.lean) 由扩张 $f:\Omega\to P$、$P$ 上的 `Grand.Arith` 系统 $G$ 和一套满足 `Fits G.W C` 的辅助标记 $C$ 构成。只要求 $f$ 提升的 $A$ 的有理素因子与 $C$ 的有理素因子对余有限个 $p$ 满足原文的 `Same`。`RationalFrame` 只要求存在 $f,G$ 并满足相应的余有限条件。`frame_iff` 证明这恰好保证至少有一套试验。辅助标记可以在进一步扩张上取得。

这三层条件要分开。试验中没有规定 $A$ 与 $C$ 在绝对素位上的选择相同，也没有给试验附加 $\gamma$、`Stable`、`AtPrimes` 或线性化后的全局比较映射。定理一的输入强于单纯存在试验，因为那里要求提升的 $A$ 本身满足 `Fits`。任意 `Base` 带有的 `Mx A` 是否足以给出标量判据仍需证明。

## 定义和证明

对素数 $p$ 和有限层可辨认的开闭条件 $B$，记 $t=(p,B)$，$V_A(t)$ 是 $A$ 作用在“位于 $p$ 且满足 $B$”的示性函数上得到的除子。对试验 $T=(f,G,C)$ 和 $b\in\Gamma_{\mathbf Q}$ 置

$$
L_T(b,t)=\deg(V-V\wedge U),\qquad
V=f_*V_A(t),\quad U=V_C(p,\{v:bv\in B\}).
$$

这里 $f_*$ 专指 Lean 中的 `f.div`。`FiniteFit` 要求给定任意有限测试集和任意 $\varepsilon>0$，存在同一 $T,b$ 使集内各项 $L_T<\varepsilon$。见 [开闭测试](Gaussian/ClopenTest.lean) 和 [单侧差值](Gaussian/Shortfall.lean)。

对 $x\in\overline{\mathbf Q}^{\times}$，令 $\ell_x$ 为原始 `logSize`，将无穷处清零得到 $\ell_x^{\rm fin}$。定义

$$
D_T(b,x)=
\deg\left| f_* A(\ell_x^{\rm fin}) - C(\ell_{b x}^{\rm fin})\right|.
$$

`ScalarFit` 只逐个要求 $\inf_{T,b}D_T(b,x)=0$，形式定义直接量化每个正误差，故也处理试验类为空的情况。距离中的 $b$ 与开闭测试中的搬移由取逆联系。保留无穷处时写 $D_T^{\rm all}$。两式见 [Trial.distance](Gaussian/TrialDistance.lean)。

1. **从算术系统恢复覆盖。** [arithmetic_probes](Gaussian/ArithmeticProbes.lean) 把原始塔上的 `AtPrimes` 与周期定理沿算术系统转移到有曲线的实现。若原处没有给出曲线，先用 [aligned_family](Gaussian/WithoutCurve.lean) 中的进一步扩张。绝对覆盖同时支配原覆盖与探测覆盖，所得连续群映射兼容时间。首次返回可以在上层读取，再由紧性和有限测试下降到下层。对固定系统，一次选取的 Galois 共轭适用于所有标记和全部素数。[coarse_of_tied](Gaussian/CofiniteClass.lean) 只先给出余有限的有理素因子比较，随后由 [exceptional_primes](Gaussian/SaturateRational.lean) 补回所有例外。最后用 `tied_unique` 消掉锚定标记上的共轭。这就给出定理一。

2. **从精确匹配改为误差等式。** 对权 $0\leq V\leq D_p$，考虑没有任何满足 $B$ 的首次返回的点集。这里的条件由相应 Galois 元素的 `Marks p 1` 读出，见 [markedBand](Gaussian/RecognizeBand.lean)。[joint_bound](Gaussian/JointBound.lean) 把漏掉部分的加权测度控制在单侧差值内。对 $B$ 和补集同时估计。首次返回读出的标记互斥，两个差值之和为 $\deg V$，得到 [joint_equality](Gaussian/SharpDescent.lean)。先用整条素数纤维作为试验恢复全部有理素因子。于是对每个试验存在 $a_T$，使
$$
L_T(b,t)=\operatorname{risk}(t,b a_T).
$$
右边在原实现上计算，试验系统只通过乘积 $b a_T$ 出现。[loss_eq](Gaussian/CompactRisk.lean) 给出等式及关于群参数的局部常值性。

3. **处理无限多个约束。** 在紧群 $\Gamma_{\mathbf Q}$ 上，对每个有限测试集和每个正误差取全部误差不超过该界的闭集。有限交非空，由紧性得到相同的群元让所有误差为零。没有假定先选出的有限层群元彼此相容。[one_alignment](Gaussian/OneAlignment.lean) 和 [stable_risk](Gaussian/RiskCriterion.lean) 将这个结论转回首次返回稳定性。反向取任意试验，用误差等式把其 $a_T$ 抵消。此处用到全部开闭条件，单独一个正测度子集不足以证明全称结论。

4. **用一个代数数同时分开有限测试。** 若 `FiniteFit` 失败，存在有限测试集 $S$ 和共同下界 $\delta>0$，每套 $T,b$ 至少有一项损失不小于 $\delta$。若有理素因子有缺口，[有理数探针](Gaussian/RationalLower.lean) 直接检测该缺口。若全部有理素因子吻合，利用赋值分离与有限个碰撞比值的规避，[split_tests](Gaussian/SplitTests.lean) 构造同一个 $x\ne0$，使每个测试纤维内外的对数值不同。它的不同取值之间存在共同正间距。结合单侧差值的下界，得到 [uniform_powers](Gaussian/UniformDistance.lean) 中的
$$
\exists x\ne0,\ \exists \varepsilon>0,\ \forall T,b,\ \forall m\in\mathbf N,\qquad
D_T(b,x^m),\ D_T^{\rm all}(b,x^m)\ \geq m\varepsilon .
$$
这证明逐个标量逼近已经足够。反向由精确开闭测试的一致性对有限支撑局部常值函数作线性展开。对两端确实有矩阵规则时，完整距离等于原有标量算子畸变的两倍。

## 反向审查

[absolute_finite_fit](Gaussian/ArithmeticWitness.lean) 构造具体存在量词下的绝对 `Base`，精确性与试验成立。[absolute_separation](Gaussian/AbsoluteSeparation.lean) 对每个 $p\geq5$ 在这样的基底上给出另一套标记，保留有理素因子、`Tied`、曲线及投影，仍有带矩阵规则的辅助试验，然而它在 $p$ 处不稳定，并满足上面的统一正下界。

**量词限制决定了这个反例的用途。** 矩阵规则位于辅助试验上。没有为改动后的标记构造 `Mx`。因而反例排除了从较弱标记公理直接推出稳定性的路线。它没有否定任意完整 `Base` 的精确性，也没有分开 Gaussian 与 Arithmetic Tensor 两个原始对象。标量距离固定了除子度和比较动作，对扩大到任意抽象张量等价后的行为尚无结论。

## 后续结果

[整数列检验](IntegerTests.zh.md) 允许每组测试更换扩张及矩阵规则，用一个非零受控交织映射比较有限组普通整数列。在已有精确参考和同一 Tied 投影时，其充要条件包括无穷处信息。对于固定表示，即使标记不变也有反例。
