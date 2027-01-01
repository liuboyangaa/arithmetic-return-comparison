# 标量图高度与独立标记的首次返回

## S1　两个原始矩阵模型之间的精确公式

在同一个满足 `World` 的 Gaussian 线性空间 L 上给定两套 `Zones`，记为 A、B，各自有原库矩阵模型 $M:\mathrm{Mx}(A)$、$N:\mathrm{Mx}(B)$。对非零代数数 x，在原库的 D 阶尺度取标量矩阵族 $S(x)_D=x^{D^2}I$。记

$$
 L_x(v)=\log |x|_v,\qquad
 U_A(x)=A.\mathrm{div}(L_x),\qquad
 d_a(x)=\operatorname{ht}\,\Gamma\big(M(S(x))N(S((ax)^{-1}))\big)
$$

其中 a 是绝对 Galois 群的元素，Γ 表示图。则有

$$
 d_a(x)=\deg\big((U_A(x)-U_B(ax))^+\big)
 =\tfrac12\deg|U_A(x)-U_B(ax)|.
$$

[LineHeight](Gaussian/LineHeight.lean) 从对角子空间在两个算子下的像计算图的度，所用逆算子的乘法顺序固定，不要求两个模型的算子彼此交换。[ScalarGrowth](Gaussian/ScalarGrowth.lean) 验证矩阵族符合原始大小界，包括 x 和逆元的有限分母条件。[Distortion](Gaussian/Distortion.lean) 给出第一式，[AbsoluteHeight](Gaussian/AbsoluteHeight.lean) 用两除子的度相等给出第二式。由此 $d_a$ 不依赖 M、N 的实现，且满足

$$
 d_a(xy)\le d_a(x)+d_a(y),\qquad d_a(x^{-1})=d_a(x),\qquad
 d_a(x^m)=m d_a(x)\quad (m\in\mathbb N).
$$

见 [HeightSeminorm](Gaussian/HeightSeminorm.lean)。使用的是乘法群的半范数，不断言正定。

## S2　逐个更换 Galois 代表没有额外自由度

以下两个量词顺序等价。

$$
 \forall x\ne0\;\exists a\quad d_a(x)=0
 \qquad\Longleftrightarrow\qquad
 \exists a\;\forall x\ne0\quad d_a(x)=0 .
$$

证明中关键的一步是把 x、y 两个测试压成一个。固定 x 时 $a\mapsto d_a(x)$ 局部常值，故只取有限多个值。取正整数 n 严格大于所有分母非零的比值 $d_a(x)/d_a(y)$。若 $z=x/y^n$ 的代价为零，三角不等式的两个方向给出 $d_a(x)=n d_a(y)$，于是两者同为零。这个论证并未把不同 x 的最优 a 当成相同。零集因此具有有限交性质，在紧 Galois 群中有公共点。见 [CompressHeight](Gaussian/CompressHeight.lean) 和 [SingleGap](Gaussian/SingleGap.lean)。

反过来，若不能同时对齐，则存在**一个**非零 x 和一个 $\varepsilon>0$，使每对实现 $M',N'$、每个 a、每个自然数 m 都满足

$$
 \operatorname{ht}\,\Gamma\big(M'(S(x^m))N'(S((a(x^m))^{-1}))\big)\ge m\varepsilon.
$$

这来自同一个 x 上的严格正最小值和齐次性。见 [IntrinsicGap](Gaussian/IntrinsicGap.lean) 的 `intrinsic_gap`。这里连每个幂上分别选择的 a 都已包括在内。

## S3　零代价恰好识别哪些数据

再设 L 具有原库的 `Sheaves`、`Places`。对固定 a，所有标量代价同时为零，当且仅当在每个有理处 r（包括无穷处）都满足以下两条。

* A 和 B 的 r 纤维权重对底测度几乎处处相等。
* 对相应的加权测度几乎所有 w，A 的代数素处标记经 a 移动后等于 B 的标记。

正向用 [RationalProbe](Gaussian/RationalProbe.lean) 读出有理纤维权重，再由扩张集 $\{x:|x|_v>1\}$ 识别代数素处。逆向须处理所有纤维权重都为零的地方。[NoOtherMass](Gaussian/NoOtherMass.lean) 用有限个有理纤维指示函数控制非负简单函数，排除漏掉的贡献。对 x 和逆元分开应用，比较差的正部，得到 [HeightCriterion](Gaussian/HeightCriterion.lean) 的 `aligned_iff`。此步没有把几乎处处等于直接替换为除子相等。

若两套数据对同一曲线 c 分别满足原始的 `Tied` 条件，投影记为 γ、δ，则零代价的 a 必满足 $\delta(z)a=a\gamma(z)$。特别地，投影相同时 a 必为单位元。证明见 [ScalarProjection](Gaussian/ScalarProjection.lean)。因此首次返回稳定性在这些对齐下不变。若同一个 p 上一侧稳定而另一侧不稳定，便得到 S2 的统一线性下界。

## S4　用高度证明首次返回的逻辑代价

固定一个满足 `ExactBase` 的原库 Base C。对同一曲线与同一投影上的另一套 Y、P，假定 P 是 Y 的原库矩阵模型，且 Y 满足 `Tied`。[ExactPrice](Gaussian/ExactPrice.lean) 的 `exact_price` 给出

$$
 \mathrm{SeparateTests}(C.\mathrm{mx},P)
 \iff
 \mathrm{ArchAgreement}(C.\mathrm{zones},Y)\ \land\
 \forall p\;\big(\mathrm{ord}_{Y,p}=\mathrm{ord}_{c,p}\ \mathrm{a.e.}
 \ \land\ \mathrm{Stable}(\gamma,c,Y,p)\big).
$$

左端就是 S2 中允许每个标量自行选取 a 的条件。无穷处需要同时比较权重和标记。因此把左端作为未经证明的额外假设会把待证的有限处稳定性一起放入输入。这个等价式明确指出了一个可能的独立证明目标，也指出了循环论证的风险。

## 适用范围

本组结果消除了固定 L、A、B 后对矩阵实现和代数数 Galois 代表的依赖。仍需分别检验改变底层空间、放弃标量族、取商、扭曲或重标度时保留哪些量。没有由这些定理推出任意两种原始几何在某个 p 存在稳定性差异，也没有证明所有自然范畴等价都会保留这里的图与度。
