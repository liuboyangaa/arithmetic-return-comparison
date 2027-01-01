# 同一个平移系统上的闭扩张与局部群

这里比较 Gaussian 原文中的 Translations 和最终参数接口。CField、AlgClosed 和 →ₒ 全按上游算子环的定义使用，不能解释成通常交换域的代数闭包。固定基底平移作用是本节的实质条件。没有从 Arithmetic Tensor Curve 构造到这个基底的同构。对两个任意选择的 Base，也没有预设或证明它们的平移系统相同。

## G1　从原始基底到局部坐标

给定任意原始 AbelianMotives.Base，取其底层 Θ 覆盖。[base_closure](Gaussian/ClosureGround.lean) 由原文的 exists_presentsCover 取得 CField、平移作用 α 和表示该覆盖的算子。利用 B.ground.large 和 B.ground.mainTheorems 得到 Integral、Hypothesis、所有素数的 HasSpin 和全体位置的 LocalGroupsTheorem。只要固定这样一个表示，[base_ground](Gaussian/ClosureGround.lean) 也适用。名称中的 closure 不表示已经选好了闭扩张。

在 α 上取一个满足 Extends 的代数闭扩张，整体群形如时间线乘紧群。对每个位置选完备化和最大局部模型。无穷处坐标使用四元数实 Weil 群，有限处坐标使用 p 进 Weil 群和单位四元数群的直积。由 Hypothesis 的 numbers 条件取数域扩张，用 IsNumbers.exists_product 重新选择有限处坐标，既保持旋转和四元数像，又使每个局部图上的 Galois 投影由一个 p 进嵌入给出。这是 [normalize 和 arithmetic_charts](Gaussian/ArithmeticCharts.lean) 的内容。

再用 [framed_closure](Gaussian/GeometryFrames.lean) 构造分解和 Frames。每个有限处读出条件是存在一个嵌入 ι，使所有局部元素 (w,a) 的投影都等于 res ι w。读出满射性来自数域层。无穷处实生成元的复共轭作用从 [有限处和无穷处的共同层](Gaussian/ArchReadout.lean) 导出，复乘法子群投影平凡。尚未在这一步引入 Langlands 对应。

## G2　强比较定理

在同一个 α 上任取两个代数闭扩张 β、δ，分别作用于 L、J，嵌入为 i、j。取两个紧群 G、H，两套算术坐标、两套局部映射以及各自满足全部有限处读出条件的 π、ρ。保留 G1 中的 Integral、Hypothesis 和 HasSpin 条件。

[all_diagrams](Gaussian/PointedComparison.lean) 给出一个延拓底层恒等的算子环映射 u、一个拓扑群同构 w 和每个位置一个时间为零的元素 gᵥ，使

~~~text
u i = j                          w : 时间 × H → 时间 × G
δ(s) u(x) = u(β(w s) x)          π w = ρ
time(w s) = time(s)              w(local₂,ᵥ(t)) gᵥ = gᵥ local₁,ᵥ(t)
~~~

最后的等式对该位置整个局部群同时成立，包含惯性、任意有符号次数和全部旋转变量。两套局部映射各自实现原文的 Decomposes。gᵥ 可以随位置变化。保留时间投影不自动给出逐点保留指定的中心时间截面。

**证明。** 用闭性延拓底层嵌入。反方向再延拓一次，由 Extends 的共轭性质修正复合得到双边逆。群同态由作用的交织方程确定，连续性由时间与全部作用值构成的闭嵌入控制，这个嵌入的恰当性来自紧群因子。[inverse_field 和 unique_transport](Gaussian/ClosureIso.lean) 说明当 u 固定时 w 唯一。若坐标从同一组选择拉回，[simultaneous](Gaussian/ClosureComparison.lean) 直接给出各处严格交换。此步只处理相依的坐标。

为处理独立选择，先比较同一闭扩张上的两个读出。将两个候选同时保留在一个公共层中，在这一层上把局部条件化成对惯性和一次 Frobenius 的检验。利用余有限的惯性约束和原文的 Frobenius 几乎处处结论，得到 [readout_unique](Gaussian/ReadoutUnique.lean) 中唯一的绝对 Galois 共轭元。公共层的满射性使等式与唯一性提升到整个群。把第二套读出沿 w 拉回，提升这个共轭元，再同时修正 u 和 w，就得到严格的 Galois 等式。

局部的独立性还需要额外论证。移动位置、完备化和最大模型时，对常数扩张及旋转表示作两次拉回。无穷处用 Pin 的正规化子修正坐标。[有限处的计算](Gaussian/AllFinite.lean) 先吸收旋转项，留下一个保次数的 Weil 自同构。对两个算术读出，[arithmetic_conjugator](Gaussian/PadicConjugator.lean) 将该自同构实现为局部绝对 Galois 元的共轭。这个元本身未必在 Weil 子群中。利用固定次数的紧纤维证明每个输入的条件是闭的。将全部条件相交后向局部 Galois 群投影，目标紧群的紧性保证投影闭，Weil 像的稠密性保证投影满，得到 [implement_all](Gaussian/CompactImplement.lean)。[cancel_arithmetic](Gaussian/CancelWeil.lean) 因而能用一个时间为零的元素同时消去该位置所有输入的差异。[every_transport](Gaussian/PointedComparison.lean) 将这一结论用于任意已给的整体交织。

## G3　最终 Datum 与无穷处方向

[有符号次数](Gaussian/SignedWeil.lean) 把原始 Deg 条件化为 p 进 Weil 群中相应次数的元素。正次数用剩余域 Frobenius 的单射性消去公共幂，负次数先取逆。限制映射单射，所以逆像在其像上唯一。[解码](Gaussian/DecodeWeil.lean) 对像外的值使用固定的 invFun，不能从它推断任意 Galois 元都是局部 Weil 元。[实生成元](Gaussian/RealGenerators.lean) 实现原文的复直线和 j。

将 Frames 转成原始 [LocalLanglandsTheory.Datum](Gaussian/RealizeDatum.lean)。[compare_frames](Gaussian/CompareFrames.lean) 和 [Similar](Gaussian/Similar.lean) 控制素点、域子群、局部参数及无穷处生成元。对于固定数域嵌入 ε，若目标满足 Laws，则源满足 Laws 当且仅当所有 x 上的无穷处嵌入在指定共轭后相同。正向传递逐项核对 Laws。逆向用分离嵌入的秩一自守资料和两侧的无穷处公式，在全部复指数参数上比较，见 [forced 与 criterion](Gaussian/ForcedOrientation.lean)。

因此若一个算术实现已满足 IsLanglands，另一闭扩张在固定坐标和 Galois 读出下恰有一个由所述 Frames 构造产生的 Datum 满足 IsLanglands，见 [one_suffices](Gaussian/OneSuffices.lean)。唯一性限定在 Receives 内，依赖给定的解码规则。无穷处方向错误可以排除该方向，但正确方向仍可能成立。本定理没有建立第一个满足八项 Laws 的实现。

## G4　全素数的精确实例与输入审计

[Construction.absolute_exact](Gaussian/AbsoluteExact.lean) 构造一个原始 Base，其覆盖绝对，且对所有有理素数都满足 ExactBase，包括 2 和 3。构造先在饱和世界保留带区域的算术分裂，再沿扩张传递矩阵和区域。原始素点的阶数由底层除子等式和覆盖比较给出。有限层分块与轨道的相容性来自 AtPrimes，逐层取交给出首次返回稳定性。[Supports](Gaussian/SourceLayers.lean) 明确列出这个构造所保留的三项数据。

对同一受支持的算术分裂 U 和任意独立区域 A，[fits_iff](Gaussian/PriceOfFits.lean) 证明

~~~text
Fits U A  ↔  有理素除子逐个相同  ∧  A 在每个素数首次返回稳定。
~~~

逆向对每个有限层的每个素理想，用首次返回恢复对应的阶函数，再用非负除子的阶判据恢复 Fits 所需的 Same。此处不能把独立标记的 Fits 当作免费的技术条件。存在一个全素数精确实例也不推出任意 Base 都精确。

## G5　一个对态射选择敏感的障碍

在任意 World 中取有限坐标集、任意逐坐标除子扭曲 D 及一个可分子空间族 F。令 keep(D,F) 为满足 Mor D D 且保持 F 中每个子空间的环境自同态环。[block](Gaussian/KeepFlags.lean) 给出 f、g 满足

~~~text
(fg − gf)² = −1.
~~~

可分性给出一个可数支撑集。把双槽打包移到其补集，在两个槽上分别做第一槽投影和互换。加法交换子的平方为负恒等。打包关系的满性和单值性把恒等式传到原空间。中性及不相交支撑使逐坐标对角算子同时保持所有给定扭曲和子空间。证明允许 F 随对象变化，特别允许任意一对子空间。

任意保单位环像都保留该方程。若预加性范畴的每个对象的自同态环都接收这样的保单位同态，它与任何张量单位具有非平凡自同态幺半群的幺半范畴之间都不存在普通范畴等价。[no_equivalence](Gaussian/AmbientObstruction.lean) 使用单位对象自同态的交换性。全忠实函子保持该交换性及非平凡性，与上述方程冲突。无需假设比较函子加性或保张量。

这只是对保留过多环境态射的一类候选范畴的排除。原始几何中的对称性、下降或等变条件可能删去双槽算子。还没有证明原始向量丛范畴逐对象满足该环映射条件，因此不能据此宣布第四阶段不等价。
