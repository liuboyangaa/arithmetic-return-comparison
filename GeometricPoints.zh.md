# 周期几何点、完备化和覆盖塔

## 比较对象与范围

本节比较 Gaussian 源码中的周期几何点与 [Arithmetic Tensor Curve I 的 The place of a point](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26408) 所描述的时间及绝对 Galois 投影。以下 G1–G4 的 Gaussian 侧使用实际原库对象做 Lean 验证。右侧是按论文陈述抽出的共同目标。代码没有导入右侧整篇论文的形式化证明。

设 $\Gamma=\operatorname{Gal}(\overline{\mathbf Q}/\mathbf Q)$。采用左作用、算术 Frobenius，时间为 $\tau$。取原库同一 $\Theta$ 上的覆盖 $N$、其群 $Z$、投影 $\gamma:Z\to\Gamma$ 及表示 $a:\varphi.\mathrm{PresentsCover}(N,\alpha)$。假设 [CoversGal](Gaussian/Cover.lean) 的余有限 Frobenius 检验。在每个单位邻域精度下，除有限多个素数外，覆盖的每个 Frobenius 元素投影后接近相应的某个算术 Frobenius。没有指定分歧处的惯性、正次数分布或无穷位标记。

* [presentation_data](Gaussian/Presentations.lean) 从实际表示和检验推出所需的算术曲线条件及导子条件。任意给定的原库 `Base` 用它自己的 `tied.isMatch` 和 `cover_iff` 满足检验。[all_geometric_points](Gaussian/InfinitePoints.lean) 给出同时适用于所有有限素数和无穷位的一个表示。这是对每个这样的基对象的定理。该语句本身不构造基对象。
* 几何点是 $\alpha.\mathrm{Place}$ 中的周期特化，$D_x$ 是它在 $Z$ 内的真实稳定子。完备化 $B$ 使用原库的 $B.\mathrm{measure}$。上一节 [M1–M4](Measured.zh.md) 的点则来自可测交叉空间，带有行测度。另有基对象所指定的独立标记。下文没有把三个定义的点自动视为同一个集合，也没有把一个空间上的处处定理移植到另一个空间。
* 原库的 `World` 和 `Integers.Large` 沿用其本义。G2 的整个轨道分支结论及 G3 的有限层共同核结论还使用 `HasReadings`。关于同一对象的不同标记，$\gamma$ 固定时讨论唯一性，$\gamma$ 改变时讨论同时共轭。

## G1　每一个有限素位几何点

对任意素数 $p$，包括 $2,3$，$p$ 上的周期点非空、传递，每个点有完备化。存在唯一的 $\gamma$ 等变映射，从这些点到全部代数素位构成的集合。其像恰是 $p$ 上的全部延拓。特别地，唯一性不以像位于 $p$ 上为假设。若 $v$ 是 $x$ 的像、$I_v$ 是惯性、$\phi_v$ 是算术 Frobenius 的任一提升，则

$$
 \gamma\{z\in D_x:\tau(z)=j\log p\}=\phi_v^j I_v
 \qquad (j\in\mathbf Z).
$$

这里 $j=0$ 给出整个惯性群。对每一个完备化和 $j>0$，把 $B.\mathrm{measure}(p)$ 限制在这个时间层再推至 $\Gamma$，所得恰为 $\log p$ 乘该陪集的归一化 Haar 概率。

**证明。** [GeometricSplit](Gaussian/GeometricSplit.lean) 从原始分解提取素数长度、共轭平均的局部公式和正时间支撑。利用完备化在非单位元处的支撑，稳定子每个正次数元素的标签都有某个素位实现。先让素位随元素变化，在 [split_reconstruction](Gaussian/SplitReconstruction.lean) 中再用首步和全部正幂的相容性、正次数支撑的反向包含以及紧切片，统一为单一素位并得到全体整数次数。这里没有从“每个元素分别存在一个素位”直接交换量词。

[Rotation](Gaussian/Rotation.lean) 在旋转图内提升单位四元数群，所取提升时间为零，且在绝对 Galois 群中的像平凡。校正转动后实现同一惯性标签，并使局部 Newton 核在右乘下不变。[Completion](Gaussian/Completion.lean) 把该不变性带到任意完备化。[GeometricLaw](Gaussian/GeometricLaw.lean) 使用陪集支撑、惯性右不变性和已确定的总质量，确定整条测度。

[GeometricMarks](Gaussian/GeometricMarks.lean) 的关键在于首步包含非恒等的 Frobenius 标签。任何等变标记必须被这个标签固定。绝对 Galois 群中非恒等元至多固定一个代数素位，故它被强制等于已重建的标记。利用 $\gamma$ 的满射性得到覆盖性。总入口为 [all_points](Gaussian/Presentations.lean)。

## G2　哪些分支由标签确定

令 $H=D_x$，$G_v=\mathrm{Stab}_\Gamma(v)$。有限素位上

$$
 \overline{\gamma(H)}=G_v,\qquad
 \pi_0(Z/H)\ \simeq_{\mathrm{top}}\ \Gamma/G_v,\quad
 [zH]\longmapsto \gamma(z)G_v.
$$

第二个公式假设 `HasReadings`。右端赋予商拓扑。由此 $Z/H$ 上的两个点同属一个连通分支当且仅当标记相同。对按时间和算术标签取商得到的返回轨道，另有无条件的 [components_intrinsic](Gaussian/TimeLeaves.lean)。其中每一条实时间轨迹的闭包恰为所在连通分支，也恰为标记纤维。

**证明。** [Decomposition](Gaussian/Decomposition.lean) 在任意有限 Galois 扩张上把分解群元素的剩余作用写为 Frobenius 的非负幂，差异由惯性修正。取遍扩张即得稠密性。标记的各个绝对值坐标局部常值，故在连通集上不变。反向先通过连通的核作用，再用稠密性取闭包。[OrbitComponents](Gaussian/OrbitComponents.lean) 用两条商映射有相同纤维，证明得到的双射是同胚。对返回轨道，则用实时间抵消逼近标签所需的整周期。

这里对 $Z/H$ 采用齐性空间拓扑。没有把整个 $Z$ 的某条实时间轨迹预设为在每个标记纤维中稠密。稠密像也不蕴含 $\gamma(H)=G_v$。

## G3　实际覆盖塔的逆极限

固定顶层 $a$。层包含下层覆盖、表示及从顶层的限制映射。层间以中间域包含为序，允许同一域的多个表示。有限层指时间零核为有限群的层，Lie 层指群满足原库的 Lie 条件。两族均取**所有**这类层，包含所有限制。无需给定可数枚举或事先挑一条共尾链。

1. [TowerAction](Gaussian/TowerAction.lean)、[Above](Gaussian/Above.lean) 从原库的覆盖关系构造作用及在上关系。[Layers](Gaussian/Layers.lean)、[Transitions](Gaussian/Transitions.lean) 证明下降唯一、满射、稳定子满映、同纤维恰相差核的作用，及过渡合成和等变性。
2. 对任何非空有向层族，令 $K_\infty=\bigcap_i\ker q_i$。给定每层相容的点 $x_i$，总有顶层点同时提升。两个提升相差 $K_\infty$ 中元素。[PlaceLimit](Gaussian/PlaceLimit.lean) 固定一层的提升，把所需条件写成该层紧核里的闭条件。任意有限批条件都能在共同高层实现。紧性给出全体条件的共同解。相同办法也确定了极限纤维。
3. [LieSystem](Gaussian/LieSystem.lean) 用单位元附近的任意小核和下层无小子群性质，证明 Lie 系统有向且共同核平凡。由此全部周期点与 Lie 层相容点族一一对应。
4. [FiniteLayers](Gaussian/FiniteLayers.lean) 用两层核的交构造共同细化。所有有限 Galois 观测都能实现为实际层。若有 `HasReadings`，共同核恰为 $\ker\tau\cap\ker\gamma$。[RecoveredSpaces](Gaussian/RecoveredSpaces.lean) 因而识别有限层点族与相应算术商覆盖的点。这里给出集合层面的双射。有限层不能凭此恢复被共同核移动的单个点。
5. 对于两端均配备绝对 Galois 投影且满足余有限检验的覆盖限制 $q$，[natural_returns](Gaussian/NaturalReturns.lean) 给出唯一的 $g\in\Gamma$ 满足 $\delta(qz)=g\gamma(z)g^{-1}$。它同时输送所有有限素位的标记和每个正次数的完备化概率。复合时唯一性强迫这些共轭元按序相乘。

注意第 5 条不把一般有限层误当成带有绝对 Galois 满射的覆盖。第 1 至 4 条是在各层自己的群和点空间里比较。

## G4　无穷位

对无穷位周期点也恰有一个等变标记，遍历全部无穷位。若 $x$ 标为 $v$，$c_v$ 是由这个位决定的复共轭，则

$$
 (\tau,\gamma)(D_x)=\mathbf R\times\{1,c_v\}.
$$

G2 的分支同胚在这里也成立。这时稳定子在 $\Gamma$ 中的像已经闭。结论没有预设一个实点或指定某个复共轭提升。

**证明。** [AtomicTerms](Gaussian/AtomicTerms.lean) 先比较有限素位的原子项，从而在无穷位隔离出置换特征标公式。[Signature](Gaussian/Signature.lean) 和 [ComplexSheets](Gaussian/ComplexSheets.lean) 把实、复嵌入数变为复共轭的定点数。选择一个参考无穷位和复共轭 $c$。设 $t$ 为有限观测，$K=\ker t$，$R=t^{-1}\{1,t(c)\}$。用 $F_H$ 表示左乘作用于 $\Gamma/H$ 的不动点计数。取 $k=F_K(1)$，$d=F_R(c)$，$b=F_R(1)$。则

$$
 k\big(d-F_R(g)\big)+(b-d)F_K(g)
$$

处处非负，恰在 $t(g)=1$ 或 $t(g)$ 与 $t(c)$ 在观测像中共轭时为零。这个判别也容许 $t(c)=1$。[InfinitySupport](Gaussian/InfinitySupport.lean) 证明它在每个正时间紧窗口上的积分为零。用支撑和紧共轭类的有限分离，推出每个正时间稳定子元素的标签要么平凡，要么为某个复共轭。

[ArchClasses](Gaussian/ArchClasses.lean) 取时间为所需正值之半的元素再平方，得到标签为单位元的时间平移。相减给出任意实时间的这种平移，再用它把一般元素移至正时间。因此整个像中的元素平方为一，故两两交换。[ArchExistence](Gaussian/ArchExistence.lean) 取分离 $c$ 和 $1$ 的一个有限观测，若所有标签都平凡，在正长度窗口上核的特征标公式给出矛盾。由一个非平凡标签所固定的位唯一，和它交换的所有标签也固定该位。最后调节时间，得到上式的两个包含。[InfinitePoints](Gaussian/InfinitePoints.lean) 将结论提升至所有无穷位点。

## 反向核查

* 把 G1 的结论换成某个有限商里一个标记的固定性，会丢失唯一性的关键。证明实际使用绝对群中非平凡元的固定点，有限商可以合并标签。
* G3 用了实际可实现层的共同细化，逐层选取同构本身不足以推出相容性。逆极限的提升和单射性分别证明。若在未控制共同核时直接断言提升唯一，会把一个商冒充顶层。
* G4 只凭平方为一不能排除全体平凡。严格正的核迹差落实了非平凡标签的存在。
* 这些结果验证了原库表示上的周期几何点、局部算术标签和覆盖限制。尚需把原库独立给出的标记同几何重建标记联系起来。这里没有得到全部局部 Langlands 嵌入、张量范畴或几何空间的等价。
