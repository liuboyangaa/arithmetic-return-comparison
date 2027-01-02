# 有限位数据、绝对剩余域与固定 Weil 商

本节对应 `ReturnComparison.Gaussian.WeilDescent` 中的 `Native` 与 `Arithmetic`。两边的变量均取值于 gln 的原生 [Langlands 类型及其表示律](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/Statements/Representations/Statement.lean#L423-L496)。文中关于 OpenAI [X 篇的局部和全局群](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L188-L227) 的对应仍是待检查的应用问题。

## 可以直接调用的结论

固定同一 Weil 候选 W，给 L、M 各一条指定的 Weil 投影 φ、ψ。假设

1. 有理数域上的 [Foundations](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/Statements/Representations/Statement.lean#L126-L135)。
2. 两侧各有 [FiniteLaws](Gaussian/NativeFinite.lean)，即有理域原生标签的 Bijection 和有穷位 AtPrime。原文的 Laws 或 IsModel 分别蕴含这两项。仍需各自的 Shape 和分解，分解存在性包含在 Shape 中。
3. W 满足 IsWeil，两个投影各自满足 IsQuotient。
4. 目标紧因子的导群满足 [Separated](Gaussian/CentralTest.lean)。每个非单位元都由一个连续满商检测，这个商模中心后是指定意义的简单 Lie 群。

[compare_finite](Gaussian/NativeIntrinsic.lean) 给出拓扑群同构 e，逐点满足 ψe = φ，保持 Galois 商、时间坐标及全部有理域标签。对每一个满足 Unramified 且两侧均满足 FiniteLaws 的数域，同一个 e 同时保持其所有嵌入和等重自守参数的原生特征函数。精确量词见 [AllNative](Gaussian/NativeComparison.lean)。Unramified 是该域的输入，不能省略。

[over_time](Gaussian/NativeClock.lean) 进一步表明，每个在给定 W 上的拓扑群同构都保持整个中心时间直线，连直线取值的紧分量也被确定。这里只需两边的分解和 Weil 商公理。做法是从模长读出实坐标，用一次非平凡的有限素数读数固定比例，再用紧因子的有限特征约束排除中心漂移。[splitting_unique](Gaussian/NativeClock.lean) 给出同一群两种分解的相应结论。

## 已消去的输入

* [NativeFinite](Gaussian/NativeFinite.lean) 到 [NativeSpectrum](Gaussian/NativeSpectrum.lean) 从有限位表示读取根和幂和。[NativeMatching](Gaussian/NativeMatching.lean) 到 [NativeTables](Gaussian/NativeTables.lean) 处理标签、行列式及特征表。[NativeShape](Gaussian/NativeShape.lean) 和 [NativeDensity](Gaussian/NativeDensity.lean) 提供形状及稠密性。比较中没有预先给定同构、共轭元或匹配的特征表。
* [AbsoluteDensity](Gaussian/AbsoluteDensity.lean) 从 Shape 获得逆 Frobenius 提升的稠密性。[Avoidance](Gaussian/Avoidance.lean) 处理有限坏集。[residue_field](Gaussian/ResidueField.lean) 给出严格的整数下降判据。绝对代数整数 y 来自指定数域 K，当且仅当对几乎所有有理素数 p 和其上每个绝对极大理想 P，都有 K 的整数与 y 模 P 同余。代表可依 P 改变。证明先让每个固定 K 的自同构固定 y，再使用无限 Galois 固定域定理。
* [IntegralDescent](Gaussian/IntegralDescent.lean) 和 [RationalDescent](Gaussian/RationalDescent.lean) 导出几乎处处模幂判据。允许目标扩域非正规，仍要求相应的本原单位根。于是 [shape_weil](Gaussian/NativeIntrinsic.lean) 导出 St_weil，早期 [compare_models](Gaussian/NativeComparison.lean) 中单列的该输入已移除。
* [NativeTate](Gaussian/NativeTate.lean) 说明一种较强的提升假设足以推出所需分离性。[auxiliary_iff](Gaussian/NativeAuxiliary.lean) 允许在另一个候选上检验分离性，且候选的 Weil 群可以不同。[auxiliary_product](Gaussian/NativeKernel.lean) 给出用核的简单因子分解验证的充分条件。这里有实质的存在性要求，等价改写本身不能凭空产生辅助模型。

## 有限层如何粘合

[NativeCompatible](Gaussian/NativeCompatible.lean) 把保持 W、Galois、时间和标签写成同一谓词。[NativeRational](Gaussian/NativeRational.lean) 在已有一个相容比较的前提下，从有理域的中心化标签判定比较轨道。[compact_compatible](Gaussian/NativeCompact.lean) 在逐点拓扑中证明相容映射集合紧。于是

* 任意多个闭约束有共同解，当且仅当每个有限子族在同一个全局比较上有解。
* [diagrams](Gaussian/NativeDiagrams.lean) 允许每一张图各有紧参数空间，并要求参数在该图所有点上共用。[literal](Gaussian/NativeDiagrams.lean) 处理逐点指定的数域子群映射。

若只知道各个有限层分别有某个抽象同构，尚未给出所需的有限同时可解性。若需要所有图共用一个参数，也不能把独立存在的参数交换量词。

## 复核及未决接口

[prepare_pinned.py](prepare_pinned.py) 从锁定的 gln 文本生成四份证明节选。脚本核对源文件的 SHA-256，发布检查再逐字节核对两个构建中的生成结果，移除会连带引入 EveryPlace.Assembly 的路径，把相应的幂判据改为显式参数。该参数由本项目的下降证明提供。生成模块参与严格编译、普通重放以及全导入图重放。原始上游文件未被覆盖。重现步骤见 [Verification](Verification.md)。

要用于原始的两套理论，还要把 [X 篇的构造](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L742-L766) 逐项送到这里的原生类型，验证标签、局部映射、两个指定 Weil 商及分离条件。特征函数相合与逐个给定的局部群嵌入相合是两个命题。[X 篇的群比较](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L406-L423) 和 gln [原生唯一性接口](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AutomorphicForms/GeneralLinear/NumberFields/Statements/LanglandsGroup/UniquenessStatement.lean#L105-L110) 可以用来检查接口差异。以上结果没有提供把两篇原文自动识别为同一模型的构造。

## 不使用第四项假设

[最大分离商](Reduction.zh.md) 给出不需要分离输入的版本，结论改为指定 Weil 群上两个内蕴商的比较。并且对每个可用数域，仅一侧标签下降就足以在两侧比较同一标签。
