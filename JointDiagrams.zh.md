# 全局同构与所有局部映射的同时检验

## 先固定问题

沿用 [混合迹定理](MixedTests.zh.md) 的原生模型输入。给定 gln 的 $L,M$ 和共同的 $W$、指定 [Weil 投影](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/Statements/WeilGroup/Statement.lean#L46-L72) $\phi,\psi$，假设 Foundations、两边的有理 FiniteLaws 和各自的 Shape。分解 $s,t$ 可以任取。合格同构仍指 [Compatible](Gaussian/NativeCompatible.lean)，要求同时保留规定的投影、时间和标签。这一节的主要结果不需要导群分离条件。一处一个障碍的加强版另有分离假设。

以 $x_i\in Z_L$ 为需要匹配的点，用一个紧参数空间 $U$ 描述可接受的目标 $y_i:U\to Z_M$，每个 $y_i$ 连续。索引 $i$ 可遍历任意集合。不同局部图可以使用不同的参数分量，有重叠或塔相容要求的图也可以共用分量。问题是有无**同一对** $(e,u)$，其中 $e$ 为合格同构，$u\in U$，且
$$
 e(x_i)=y_i(u)\quad\text{对所有 }i.
$$

[等价定理 joint_iff](Gaussian/JointDiagrams.lean) 给出以下充要条件。任取有限源点集 $S\subset Z_L$、有限图指标集 $D$、有限有理标签集 $J$ 和 $\varepsilon>0$，都可以给 $S\cup\{x_i\mid i\in D\}$ 中的点赋目标值 $f$，并取一个 $u\in U$，同时满足

* 对 $a\in S$，$\psi f(a)=\phi(a)$。
* 对 $i\in D$，$f(x_i)=y_i(u)$。
* 对 $P\in J$ 和 $a,b,c\in S$，
  $$
    \big|\chi_L(P,abc^{-1})-\chi_M(P,f(a)f(b)f(c)^{-1})\big|\le\varepsilon .
  $$

[FiniteTest](Gaussian/JointTests.lean) 用全定义函数书写，只有这些有限点的值受限。没有要求 $f$ 为群同态、连续、单射或满射。量词允许扩大 $S$ 包含所有受检的 $x_i$。因此第二项涉及的点不受第一项约束的情况不会留下漏洞。取特别小的 $S$ 或逐条独立选择 $u$ 都不足以代替全部测试。

## 为何能保持全部局部等式

1. 每个 $\psi$ 纤维是一个紧核的平移。所有逐点在 $W$ 上相合的函数组成紧乘积。把任一有限测试的赋值在受检点以外改成逐点落在正确纤维中的值，保持全部已测等式。这个操作使用 $\psi$ 满射。再与紧参数 $U$ 作乘积。[JointErrors](Gaussian/JointErrors.lean) 和 [JointLimit](Gaussian/JointLimit.lean) 对有限个闭条件和任意小的误差使用有限交性质，得到在整个 $W$ 上相合的一个函数 $F$ 和同一个极限参数。它们满足每一条图等式和所有精确三元迹等式。
2. [逐函数识别](Gaussian/JointRecognition.lean) 证明这样的 $F$ **本身**就是合格同构。在混合迹定理中，先得到同构再作投影校正可能改变 $F$，这里需要另外的论证。由 [原生有理标签](Gaussian/MixedRational.lean) 得知，紧因子投影上的每一对探针都满足三元迹等式。取第三个源点等于前两者之积，目标紧投影的单位元分辨性给出乘法。纯时间元素也必被送到紧投影的单位元。因此这个紧投影精确地经源紧因子分解。见 [JointRecover](Gaussian/JointRecover.lean)。
3. 原有的 $\psi F=\phi$ 已经给出相同时间和 Galois 投影。[识别紧因子](Gaussian/JointRecognises.lean) 用连续性与核上迭代满射论证恢复拓扑同构。再把时间补回，所得提升在每个点都等于原来的 $F$，见 [JointLift](Gaussian/JointLift.lean)。由有理测试恢复所有适用数域的标签。这一步没有作任何共轭校正。
4. 同一识别还说明，合格同构的函数集合就是紧乘积中由精确三元迹等式切出的闭子集。[compact_all 与 closed_family](Gaussian/JointCompact.lean) 于是把 [早先的紧性结论](Gaussian/NativeCompact.lean) 推到没有分离假设的原群。在本节有理模型假设下，对任意多个逐点拓扑闭条件，同时存在合格同构等价于每个有限子族都能由一个合格同构同时实现。空子族也包括在内，故没有偷用预先存在的同构。

## 把局部群放入同一检验

在 [gln 原始 Langlands 结构](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/Statements/Representations/Statement.lean#L378-L435) 上，有限素数 $p$ 取整张 $\mathrm{fin}_p$，无穷处取 $\mathrm{inf}$。在每处 $v$ 容许一个共轭元 $z_v$。它必须在该处所有自变量上通用。目标等式为
$$
 e(j_{L,v}(a))=z_v j_{M,v}(a)z_v^{-1}.
$$

[JointArguments](Gaussian/JointArguments.lean) 的索引是所有有限处 Weil 度为 $+1$ 的元素配任意 Deligne 分量，再加上整个实 Weil 群。这个正号是局部次数映射的约定，勿与另一个紧化坐标下的 Frobenius 记号混同。固定一个次数为一的 $t$。对任意 $a$，$at^{-\deg(a)}t$ 也有次数一。两个同态在整个一次层上相等，通过消去 $t^{-\deg(a)}t$ 就在全群上相等。特别地，这包含全部惯性方向，要求逐个改变一次元素的惯性分量。只对每个素数选一个 Frobenius 提升不能援引这个消去论证。

* [pinned_iff](Gaussian/JointPlaces.lean) 以 $\prod_v\ker\psi$ 为紧参数，给出保留 Weil 定位的完整判据。若有解，则两个局部映射在 $W$ 上的像必相同。应用到不同表述前还要识别相同的局部群、Weil 群和定位。
* [all_places](Gaussian/JointRotations.lean) 允许每处在整个目标群中取共轭元。因时间因子中心化所有元素，舍去其时间坐标不改变共轭作用，于是紧因子之积已经足够。仍要求全局同构覆盖指定的 $W$。
* [places_iff](Gaussian/JointPlaces.lean) 也允许附加任意由紧参数连续给出的共轭元条件。对一个扩张塔使用这种写法时，每层仍须给出实际的相容条件并验证有限测试。

## 一个地方能排除所有比较的情形

在保留定位的版本，另假设目标紧因子的导群满足 [Separated](Gaussian/CentralTest.lean)。这时所有合格同构都在同一个核共轭轨道里。[at_one_place](Gaussian/JointOnePlace.lean) 先把随样本变化的同构移到一个固定同构上，变动可吸收到同一处的核共轭元里。再用核的紧性把有限样本拼成全处等式。最后逐处取这些共轭元。由此得到 [place_by_place 与 single_bad_place](Gaussian/JointObstruction.lean)。

若已经存在合格全局同构，则不能同时匹配全部局部图，当且仅当存在**一个固定的地方和该处一个固定的有限样本集**，使所有合格全局同构和所有核共轭元都至少错一项。有限样本集不随比较改变。若全局同构本来就不存在，否定式中的全称量词真空成立，所以不能把这种情形解释为某处有惯性障碍。没有分离条件时，前面的同时检验仍可用，这里没有把不同地方的独立选择自动拼起来。

## 对照原文与尚缺的输入

[ATC X 的局部比较定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L283-L318) 在有限处分开处理每个 Weil 元素生成的循环群与 Deligne 因子。在这些子群上分别取得的共轭元可能不同。原文另给出可覆盖整处的条件，并明确留下分歧惯性的剩余问题。[定位的独立性](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L2055-L2063) 是该文框架内关于共同选择的论断。这里未将 gln 核和论文的导群直接认同，也未把该文定理变为两个实现之间的同时选择定理。上述判据没有给出实际不匹配的地方。尚须把两份原始构造送入同一个模型，证明所需的 Weil 定位、标签对应和所有有限测试，或发现排除全部候选的证据。
