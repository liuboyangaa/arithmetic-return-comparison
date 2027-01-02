# 在指定 Weil 群上的最大分离商

## 结论和输入

[Reduction.compare](Gaussian/UniversalComparison.lean) 比较两个 gln 原生的 Langlands 模型。用 $L,M$ 同时指它们的拓扑群，取同一 Weil 候选 $W$ 及两条指定投影 $\phi,\psi$。假设有理数域满足 Foundations，两边分别满足 [FiniteLaws](Gaussian/NativeFinite.lean) 和 Shape，给定 Shape 所保证存在的两组分解，且 $W$ 满足 IsWeil，两条投影分别满足 IsQuotient。各假设的来源见 [原生接口](NativeComparison.zh.md)。这里不再假设 Separated、TateLifts 或独立辅助模型存在。

对拓扑群 $D$，定义
$$
 J(D)=\bigcap_{a:D\twoheadrightarrow T}\ker a,\qquad N_\phi=J(\ker\phi)\subset L.
$$
测试 $a$ 遍历所有到 Hausdorff 拓扑群的连续满同态，要求 $T/Z(T)$ 满足 gln 的 Lie.IsSimple。内核按子群的包含映入 $L$。称 $J(D)=1$ 的群为分离的。这里只涉及这族满商对点的分离性。

**比较定理。** 两个 $N$ 都是闭正规子群。存在一个拓扑群同构
$$
 e:L/N_\phi\xrightarrow{\ \sim\ }M/N_\psi
$$
使得 $\bar\psi e=\bar\phi$。其图上的任意代表 $x,y$ 满足 $\psi(y)=\phi(x)$，Galois 像、时间坐标完全相等。两边的整条时间直线在商中的像也逐点对应。

再取任意数域 $E$，在该域给定 [Unramified](Gaussian/NativeRoots.lean) 和两边的 FiniteLaws。前者要求每个等重参数的原生根在余有限处给出 Satake 数据。在有理域上这由已列出的 Foundations 保证。对每个嵌入 $i$ 及每个等重参数 $P$，下列三项等价。

1. 对每个 $u\in N_\phi$ 有 $\chi_L(i,P,u)=\chi_L(i,P,1)$。
2. 对每个 $v\in N_\psi$ 有 $\chi_M(i,P,v)=\chi_M(i,P,1)$。
3. 对每个满足 $e([x])=[y]$ 的代表对都有 $\chi_L(i,P,x)=\chi_M(i,P,y)$。

同一个 $e$ 适用于所有这些域和标签。严格量词在 [Catalogue](Gaussian/UniversalCatalogue.lean) 中。特别地，被动地要求两边都下降会错过这个结论。若某个标签不下降，则把该标签作为商上的点值函数来比较会依赖代表元。这里没有证明实际存在这样的标签。

## 为何称为最大

[KernelIntersection](Gaussian/KernelIntersection.lean) 证明 $x\in\operatorname{Der}G$ 被全部上述满商消去，当且仅当它落在 gln 紧因子的 [CentralIsogenyKernel](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/LanglandsGroupIsogeny/Statement.lean#L15-L22)。一个方向利用伴随满商，另一个方向对每个极大正规子群取闭交换子商，证明剩余交在导群中心。再用 [kernel_equiv](Gaussian/NativeKernel.lean) 把紧因子的导群和实际 Weil 核识别。[defect_eq](Gaussian/IntrinsicDefect.lean) 因而把投影核写成 $N_\phi$，与紧分解无关。不需要它在整个非连通群中中心。

[MaximalQuotient](Gaussian/MaximalQuotient.lean) 和 [SeparatedQuotient](Gaussian/SeparatedQuotient.lean) 给出两个互补方向。

* $\ker\bar\phi$ 分离。投影在核上依然是开满射。若一个非单位元无法检出，其任意提升在原核上被全部试验消去，因为每个试验均杀死 $N_\phi$，经此开满射连续下降。这与该元素非平凡矛盾。
* 给定任意连续满同态 $q:L\to H$ 和连续同态 $\theta:H\to W$，若 $\theta q=\phi$ 且 $\ker\theta$ 分离，则存在唯一的连续满同态 $g:L/N_\phi\to H$ 使 $g[x]=q(x)$ 且 $\theta g=\bar\phi$。理由是 $q$ 在核上仍满，故每个检验 $\ker\theta$ 的试验都能拉回。

最大性限于给定 Weil 投影上、目标核分离的连续满商。这个普遍性质没有判定两个未取商的群是否同构。


## 如何构造比较

1. [ProjectData](Gaussian/ProjectData.lean) 将原生局部数据沿满同态投影。做法是逐项投影有限位和无穷位的群元素。[ProjectTests](Gaussian/ProjectTests.lean) 把商上任意有限维酉试验拉回。由于满射，局部球面条件和全域点值相等都能用原群检验。用 [ProjectClock](Gaussian/ProjectClock.lean) 原样保留时间因子。投影后 Frobenius 集合的双向包含用到共轭元也可以提升。
2. [NativeFlat](Gaussian/NativeFlat.lean) 从原假设构造同源比较。这里第一次使用 gln 同源唯一性，其输出是两个紧因子分别除以各自的 CentralIsogenyKernel 后的适配同构。此时并没有指定它对 Weil 的作用。[ReducedWeil](Gaussian/ReducedWeil.lean) 在商上的同一族有理特征标上做校正。对余终数域塔的各层，从原生局部提升推出商上的同秩试验，使用 [校正定理](Gaussian/NativeCorrection.lean) 选出一个共轭元。一个校正同时适用于整条 Weil 投影，也不改变时间坐标。
3. 最后用 [present](Gaussian/UniversalLabels.lean) 把这个依赖分解的具体商换成内蕴商。所得映射的定义域和值域均不再依赖分解。此步骤本身没有证明同构唯一。

## 单侧下降如何强制另一侧

固定数域 $E$ 的嵌入。先假定右侧标签下降。用 [char_iff](Gaussian/ProjectCharacters.lean) 在固定子群上下降酉表示。证明用到酉矩阵的迹若等于维数则矩阵为单位阵，以及投影限制到固定子群仍是开满射。将所得特征标沿比较拉回到左边。

现在使用原生等重参数的余有限局部矩。对每个 Galois 固定子群的权特征标，分别在两侧取所有共轭分支的加权诱导和。右边已下降的标签给出的和在核上平凡。左边的原标签在这里尚未被证明下降。对有理素数的余有限集合，两侧每个分支的局部矩以及权都相等。由左边的有理试验分离性，可在原群上把诱导和的相等推广到每一点。再用所有权特征标恢复指定分支上的等式。[ProjectTransfer](Gaussian/ProjectTransfer.lean) 和 [ProjectSides](Gaussian/ProjectSides.lean) 记录了先比较总和再恢复单个分支的次序。[ProjectRead](Gaussian/ProjectRead.lean) 处理局部试验选取的独立性。固定子群外两侧均按原定义取零。交换左右后由 [agreement_iff](Gaussian/ReducedCriterion.lean) 得到析取形式。取与单位元配对的代表即得两个方向的下降条件。

## 和两份来源的距离

同源、中心核和 Weil 投影在本节中都按 gln 的 Lean 定义解释。[ATC X 的群条件](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L742-L763) 提供了相关的乘积描述。若其核在上述接口下有相应的拓扑群乘积分解，并验证因子的简单商条件，则分离性可由 [product](Gaussian/Subdirect.lean) 所在的试验理论推出。缺口仍是逐项识别该论文的模型、指定 Weil 投影、有限位标签及原生律。没有用比较定理的结论补足这些输入。

## 对原群的提升

[提升定理](CyclicLifts.zh.md) 给出商群上单一共轭轨道、同时满足闭条件的判据，以及原群在所有闭单生成 Galois 子群上的同构。所选提升保留全部可用标签，仍须检验它们在不同子群之间的乘法相容性。
