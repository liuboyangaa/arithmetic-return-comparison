# 分歧点上的返回概率与独立标记

本文比较三个不同对象。第一个对象是原库 $\kappa_{\rm total}$ 的投影，第二个是已知重建标记 $w$ 时的条件分布，第三个是已知原点 $x$ 时的单行测度 $\kappa_x$。三者逐层增加信息。结论 M1、M2 对前两个对象给出精确等式。M3 对第三个对象给出一致的双向界。M4 将独立标记问题化为原库局部除子的一个单向不等式。

## 范围和记号

使用 [C1–C4](CoverComparison.zh.md) 所涉及的 Gaussian 原库。设 $c$ 为带移动除子和图结构的曲线，$\gamma:Z\to G=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ 满足原库 `Matches` 条件。任意原库 `AbelianMotives.Base` 都给出这样的数据。该条件允许从全局谱读出有限置换迹。它没有输入分歧点的逐点 Haar 公式。原库的谱定理在 Lean 中由 `Zeros.riemann Main.riemann` 取得。

固定任意有理素数 $p$，包含 2、3。记 $d\lambda_p(x)=a_p(x)\,dx$，其中 $dx$ 是原库的体积，$a_p=c.\mathrm{ord}\ p$。这是概率测度。令 $\nu_p$ 是 $G$ 的 Haar 概率在 $p$ 的延拓集合上的像，$w=f(x)$ 表示从稳定子重建的标记。对于正整数 $j$ 和 Borel 集 $U\subseteq G$，写

$$
E_j(U)=\{z\in Z:\operatorname{pos}(z)=j\log p,\ \gamma(z)\in U\}.
$$

记 $H_{w,j}$ 为 $I_w$ 上的 Haar 概率平移到算术 Frobenius 的 $j$ 次幂所在陪集得到的测度。它不依赖于提升元。这里的 $I_w$ 是整个惯性群。正次数能保证返回元非平凡，使它唯一确定延拓。零次的恒等元没有此性质。

## M1 · 重建标记及整体概率

[Decoder](Gaussian/Decoder.lean)、[Weights](Gaussian/Weights.lean) 和 [Distribution](Gaussian/Distribution.lean) 给出可测 $f$，满足 $f_*\lambda_p=\nu_p$，且对 $\lambda_p$ 几乎处处的 $x$，稳定子的完整时间及 Galois 像正是 $w=f(x)$ 的局部群。任意一个正次数的返回都足以读出同一个 $w$。解码器在无效输入上选择的默认值不参与结论。

[Aggregate](Gaussian/Aggregate.lean) 的 `gaussian_law` 给出

$$
\kappa_{\rm total}(E_j(U))
=\log p\int H_{w,j}(U)\,d\nu_p(w).
$$

**证明。** 对局部常值的标记测试，允许的返回元集合是紧集。它是一个闭的共轭参数集与紧陪集之积的连续像。因此解码器可测。原库的正次数切片总质量为 $\log p\,a_p(x)$，由支集定理将标记限制改写成切片上的解码限制。对切片积分并使用整体测度的共轭不变性可知标记分布不变。紧齐性空间上的不变概率唯一，故得到 $\nu_p$。

为恢复完整的整体测度，先对任意数域 $F$ 使用置换表示。将嵌入按取剩余映射分组，同一组正好是一条惯性轨道。对 $F$ 中位于 $p$ 上方的素理想 $\mathfrak p$，剩余次数记为 $d_{\mathfrak p}$。算术 Frobenius 在对应的剩余嵌入上形成长度 $d_{\mathfrak p}$ 的循环。因此

$$
\Lambda_F(p^j)=(\log p)\sum_{\mathfrak p\mid p,\ d_{\mathfrak p}\mid j}d_{\mathfrak p}.
$$

右边除以 $\log p$，既是固定剩余嵌入数，也是惯性平均后的置换迹。原库的导子与迹公式遂给出两侧在所有开子群置换角色上的相同积分。这一步用到了分歧层，未将剩余嵌入数换成域嵌入数。

单用置换角色一般无法区分生成同一循环子群的不同元素。为每个有限观测附加前面已构造的循环商，令两侧都集中在同一指定纤维上。它能在观测所需的阶数内辨别生成元的幂。`clock_comparison` 由此得到各个共轭类的相同质量。两测度均共轭不变，故对每个有限观测的单个纤维相等，进而对整个 $G$ 相等。参见 [Reduction](Gaussian/Reduction.lean)、[Euler](Gaussian/Euler.lean)、[Averaging](Gaussian/Averaging.lean)、[Trace](Gaussian/Trace.lean) 和 [Central](Gaussian/Central.lean)。

## M2 · 给定标记后的精确条件律

任意可测、几乎处处实现稳定子重建的 $f$ 都满足

$$
\int_{f^{-1}(B)}\kappa_x(E_j(U))\,dx
=\log p\int_B H_{w,j}(U)\,d\nu_p(w)
$$

对每个可测标记集合 $B$ 和每个 Borel 测试 $U$ 成立。证明见 [Haar](Gaussian/Haar.lean) 和 [Conditional](Gaussian/Conditional.lean) 的 `conditional_law`。惯性 Haar 在共轭下传输，由此得到可测核。将 $B$ 拉回到解码器，应用 M1 的整体公式，再用乘积积分公式即可。左侧使用 $dx$。如果改用 $\lambda_p$，就要将被积函数除以 $a_p(x)$。

在 $a_p(x)>0$ 的有效集合上令

$$
R_{x,j}(U)=\frac{\kappa_x(E_j(U))}{\log p\,a_p(x)}.
$$

M2 正好说明 $R_{x,j}$ 在已知 $f(x)$ 时的条件平均是 $H_{f(x),j}$。[Pointwise](Gaussian/Pointwise.lean) 的 `pointwise_iff` 给出更强等式的充要条件。固定 $j>0$，几乎处处 $R_{x,j}=H_{f(x),j}$，当且仅当每个有限商的每个纤维 $U$ 上的 $R_{x,j}(U)$ 都几乎处处是 $f(x)$ 的可测函数。充分性先由 M2 识别该函数，再用 $G$ 的开闭集族可数性取得共同满测集。这里没有假定给定标记后原点唯一。

## M3 · 单行测度的定量比较

[Relative](Gaussian/Relative.lean) 的 `gaussian_measured` 对每个 $p$ 给出一个 $\lambda_p$ 满测集。其上同时对所有 $j>0$ 和所有 Borel 集 $U$，$R=R_{x,j}$ 是概率，且 $H=H_{f(x),j}$ 满足

$$
(1-p^{-j})R(U)\le H(U)\le (1+p^{-j})R(U).
$$

两者等价为测度类，且按概率事件的上确界定义总变差距离时，

$$
\sup_U |R(U)-H(U)|\le \tfrac12 p^{-j}.
$$

**证明。** 固定有效点 $x$ 与一个有限群观测 $t$。把时间和观测标签同时固定为 $z$ 的时间和标签，所得块的 $\kappa_x$ 质量记为 $k(z)$。对稳定子元素，只要块不含恒等元，$k(z)$ 有限且严格为正。记 $d(z)=1/k(z)$。由原库的接触乘积不等式与逆变换公式，当涉及的块都避开恒等元时，

$$
d(zu)\le d(z)+e^{-\operatorname{pos}(z)}d(u),
\qquad k(z^{-1})e^{\operatorname{pos}(z)}=k(z).
$$

第二式的指数方向很重要。取 $\operatorname{pos}(z)=j\log p$，$E=p^j$，$A=(\log p)a_p(x)$，令 $r$ 为有限观测下惯性像的大小。对该像的各元素选择时间零提升 $u_i$。由正次数的总质量公式和已证明的完整稳定子像，对 $n>0$ 有

$$
\sum_i k(z^nu_i)=A,\qquad |d(z^n)-d(z^nu_i)|\le C_i E^{-n}.
$$

平移估计来自先右乘 $u_i$ 再右乘 $u_i^{-1}$。若该标签是单位，两个块相同，直接取 $C_i=0$，不使用单位块的质量。将每个不等式乘上自身的 $k(z^nu_i)$ 再求和，得到
$|d(z^n)A-r|\le A\,\max_i C_i\,E^{-n}$。这一顺序避免假定各个质量有一致的正下界。对 $z^{n+1}=z z^n$ 与 $z=z^{n+1}z^{-n}$ 分别用乘积不等式，得到

$$
|d(z^{n+1})-d(z)|\le E^{-1}d(z^n).
$$

乘以 $A$ 再取极限，得 $(1-E^{-1})k(z)r\le A\le(1+E^{-1})k(z)r$。陪集上的每个有效块具有 Haar 质量 $1/r$，其余块在两侧都为零。于是得到每个有限观测上的比较，常数与层无关。

对紧集 $C\subseteq V$ 和开集 $V$，在 $G$ 中用开正规子群隔开单位与 $C^{-1}V^c$。相应有限商中所有碰到 $C$ 的纤维组成夹在 $C$ 和 $V$ 之间的开闭集。用测度正则性传递双向不等式。因 $p^{-j}<1$，两测度相互绝对连续。将偏差对 $U$ 和补集各估计一次，取较小者便得到上面的因子 $1/2$。

形式化分别见 [Balance](Gaussian/Balance.lean)、[Packets](Gaussian/Packets.lean)、[Drift](Gaussian/Drift.lean)、[Estimate](Gaussian/Estimate.lean)、[Cylinders](Gaussian/Cylinders.lean) 和 [Probabilities](Gaussian/Probabilities.lean)。

## M4 · 独立标记的单向除子检验

对另给的 Gaussian 原库 $A:\mathrm{Zones}$，取任一正整数 $j$。对原库意义局部常值的标记集合 $B$ 定义

$$
d_B=\operatorname{order}(A.\mathrm{div}(\mathrm{oneOn}(p,B))),\qquad
e_B(x)=\frac{\kappa_x(E_j(\mathrm{decode}_{p,j}^{-1}(B)))}{\log p}.
$$

$e_B$ 具有原库的正则性。以下两条等价。

* 对每个这样的 $B$，$d_B\le e_B$ 在原体积下几乎处处成立。
* 独立素除子的阶函数与 $a_p$ 几乎处处相等，且独立标记满足首次返回稳定性。即在其自身素除子概率下，几乎处处对每个被选择的延拓，所有首次返回均投影为该延拓的算术 Frobenius。

**证明。** 全集测试给出两个阶函数间的单向界。积分都为一，故二者相等。在正权重部分，$d_B$ 和 $e_B$ 分别是独立标记及重建标记落入 $B$ 的指示函数乘相同权重。用测试及其补集，得到两个指示函数几乎处处相等。只取可数的 $b\in\overline{\mathbb Q}$ 和有理阈值 $q$ 所给出的测试 $|b|_w<q$，就足以同时确定整个绝对值。由已有的首次返回判据完成正向证明。反过来，稳定性和阶相等直接给出每个测试的等式。详见 [Cuts](Gaussian/Cuts.lean) 与 [Stability](Gaussian/Stability.lean) 的 `below_iff` 和 `base_below_iff`。

该判据不预设两套阶数相同，也不预设标记之间有映射。它仍要求一个可独立核查的除子不等式。对任意给出的 `Zones`，仅有边际概率相同不足以推出这个不等式。

## 反向核查和原文范围

1. [算术张量曲线 I 的 The place of a point](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26382) 断言每个几何点的精确正次数概率。这里只在 Lean 中验证了 Gaussian 一侧和共同目标公式，张量侧采用原文证明。
2. M2 的条件平均不能直接改成 M3 单行测度的等式。M3 的界随次数趋于零，这不使某个固定次数的偏差自动消失。不同次数也没有在这里假定卷积半群律。
3. M3 不用 M4 的独立标记一致性。M4 使用切片支集和总质量，无需 M3 的定量界。不存在用单行 Haar 公式来证明其自身输入的依赖。
4. 这些结论尚未把原库的几乎处处交叉测度与另一种几何点模型中的逐点完备化测度识别。两条路线的量词和对象必须分别报告。
