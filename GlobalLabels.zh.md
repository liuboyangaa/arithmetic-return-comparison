# 从中心同源到同一个保持全体数域标签的同构

以下结果以原文的 Isogenous、Datum 和 Attached 为输入。它们解释了在什么条件下，建立有理层的匹配就足以控制全体数域。本文没有把特征标半环的同构直接当作张量范畴等价。

## L1　消去中心核

令 G 为紧 Hausdorff 拓扑群，D 为上游 Der G。假定每个非单位 d ∈ D 都能被一个连续满同态 φ 从 D 到 Hausdorff 拓扑群 T 检出，且 T 除以中心满足上游 Lie.IsSimple。这是 [Separated](Gaussian/CentralTest.lean)。可以对不同 d 取不同目标。若 D 是一族这样的 T 的拓扑子直积，用坐标投影即可，见 [subdirect 与 product](Gaussian/Subdirect.lean)。

**结论。** 原始 CentralIsogenyKernel G 平凡。设 m 是 D 到 T 除以中心的复合核，视为 G 的子群。它闭、真且被 D 规范化。任何较大的闭正规子群在目标中的像都闭且正规，故为单位或全群。前者使原子群仍等于 m，后者使它等于 D。因此 m 属于定义中用到的全部极大子群之列。对 y ∈ m，φ(y) 属于中心，故闭交换子群 closure([D,m]) 落在 ker φ 中。定义中的中心同源核落入每个这样的闭交换子群。以检出 d 的 φ 测试即得结论。详见 [MaximalCut](Gaussian/MaximalCut.lean)、[AdjointCut](Gaussian/AdjointCut.lean) 和 [kernel_bot](Gaussian/CentralTest.lean)。

对两个带 Galois 投影及 Frobenius 族的群，上游 Isogenous 包括两侧中心核平凡性的等价、商上适配的同构及商上的唯一性。因此只需在目标一侧施加上述分离性。[CentralKernel.lift](Gaussian/OriginalLift.lean) 将两个平凡核商映射变成拓扑群同构，逐项还原投影和余有限测试。得到的同构 w 满足

* 两侧到同一个 Galois 群的投影严格相同。
* 对目标的每个连续 Lie 群测试，在该测试的一个余有限素数集上，源 Frobenius 像与目标 Frobenius 经测试后共轭。
* 任何满足这两项的同构都是 w 预合成一次源 Galois 核中的内共轭。

余有限集可以依测试而变。唯一性利用了 Isogenous 自身的唯一性子句，仅存在一个适配的商同构不够。这个提升没有选取中心扩张的截面。

## L2　有理层与时间

设 D、D′ 是两份原始 Datum。对每一侧给定 [Clock](Gaussian/Clock.lean)，即整体群到乘法记号的实时间线与紧群之积的拓扑群同构。要求每个 p、局部次数 n 和旋转变量处的时间读数为 n log p。到绝对 Galois 群的投影由紧因子读出。[from_modulus](Gaussian/FromModulus.lean) 证明最后这点从时间分解和前述条件自动得到，原因是连续同态在连通实直线上的像落入全不连通群的单位分支。原始绝对值条件本身仍需提供。

固定一个从紧因子到紧因子的比较 w，满足 L1 头两项。用时间上的恒等与 w 相乘，再经两侧分解得到整体同构 e。对有理域假设两侧各自满足 [Correspondence](Gaussian/Correspondence.lean)，其三项内容是可实现的自守球面谱给出参数、每个参数来自这种谱、同谱的参数有相同迹。原始 Laws 蕴含三项。

在原始 Unr 里一次检验对应 **−1 次**。先把一个次数 −m 的迹化为同素点一个次数 −1 代表的 m 次幂的迹。两者在球面谱上都是 m 次幂和，包括 m 为零的情形。由 [collapse](Gaussian/RationalCollapse.lean)，这项替换可以对每个固定表示在余有限素数外作出。一次代表的时间坐标相等，紧因子由 L1 在对应酉群测试下共轭。再取幂并用迹的不变性，得到 [RationalRead](Gaussian/KeepsRational.lean)。

## L3　用扭曲分辨单个分支

固定有限数域嵌入 η。令 B 为绝对 Galois 群中逐点固定 η 的开子群，H 为它在源群 Z 中的原像。为左陪集 c 选任意代表 t_c，记 b_c(x) = t_c⁻¹ x t_c。设 f 是 Z 上的连续函数。对 B 的一维酉特征 ψ，把 ψ 与 Galois 投影的复合在 H 外延为零，记为 wψ。考虑有限和

~~~text
Tψ f(x) = Σ_c wψ(b_c(x)) f(b_c(x)).
~~~

若所有这些有限和恒为零，则 f 在 H 上恒为零。证明用到 Galois 投影是开映射，这由时间分解及紧因子的满射性保证。原始 Kummer 扭曲结论提供任意小的 v 以及可随 v 改变的 ψ，使全部 b_c(v) 在 H 中，权仅在基陪集为 −1，其他处为 1。见 [KummerTwists](Gaussian/KummerTwists.lean) 和 [detects](Gaussian/DetectSheet.lean)。

比较 x、vx 的两个零和，利用分支乘法和权的模至多为一得到

~~~text
2 |f(b_base(x))| ≤ Σ_c |f(b_c(x)) − f(b_c(vx))|     (x ∈ H).
~~~

右侧随 v 趋于单位而趋于零，且与 ψ 的连续性模无关。基陪集的代表属于 H，先在 H 中变换 x 就能读出任意 f(x)。这给出 [detected](Gaussian/DetectFunction.lean)。没有要求 H 正规，也没有把各分支的和相等直接提升为各项相等。

## L4　一次选择，所有数域

取源、目标各一个正特征标，在 η 上的局部迹表相等。把它们分别在域子群外延零，再沿 e 拉回目标函数，取差 f。对每个 ψ，扭曲诱导的迹在有理素数的一切测试上由有限分支和计算。回返的分支用对应数域上的谱表，未回返的同时为零。由于 e 交换 Galois 投影，扭曲权也一致。用 [rational_bridge](Gaussian/RationalRead.lean) 把余有限处的等式提升为整体迹相同，得到 Tψ f 恒等于零。L3 证明两个正特征标在这个特定的 e 下逐点相等，见 [all_fields](Gaussian/AllFields.lean)。

最后按目标参数的迹选源特征标，将逐点结论带回 Unr。由每个素点的所有幂迹恢复测试的等价，再按原始定义逐项传递 Attached。由此得到 [Clock.simultaneous](Gaussian/SimultaneousFields.lean)。

> 两个满足有理层 Correspondence 的 Datum 有上述时间分解，紧因子满足原始 Isogenous，且目标导群满足 Separated。则存在一个保持时间截面和 Galois 投影的拓扑群同构 e。对任意数域嵌入 η，只要双方分别在 η 满足 Correspondence，就对所有秩、目标参数 ρ 及实等压和 P 有
>
> D′.Attached η ρ P ↔ D.Attached η (ρ ∘ e) P。

e 在量化 η 之前选定，所以对嵌套和不嵌套数域使用同一个映射。结论没有把所有局部群同态逐点识别，也没有先假定两边自守标签的对应。

## 原文如何进入

Gaussian 侧 [St_isogenous 的定义](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/LanglandsGroupUniqueness/Steps.lean) 与 [s_isogenous 证明](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/LanglandsGroupUniqueness/CompactFactorIsogeny.lean) 指出了输入的来源。若有两个原始 IsLanglands 和相应 Splitting，就有原文的中心同源。这里的 Lean 证明直接导入了 Isogenous 的定义，并未重编该上游大定理。验证两份几何给出的模型满足其全部前提仍需另行完成。

Tensor 侧 [X 的共同商](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L406-L472) 和 [简单因子分解](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex#L731-L768) 给出寻找紧导群分离族的依据。需要把论文中的因子、拓扑及简单性与 Lean 的 Der 和 Lie.IsSimple 对齐。X 中在两个同时带标记的 Tensor 模型之间的定理不能直接应用于尚未验证属于该类的 Gaussian 模型。
