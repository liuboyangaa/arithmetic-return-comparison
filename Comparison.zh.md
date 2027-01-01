# 两种算术曲线的返回群、有限商与截面核

本文比较 [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) 中的 Gaussian 曲线与 [OpenAI 的算术张量曲线](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026)。行号、所用版本和逐项依赖见 [原文索引](Sources.md)。下文以 G、T 指两侧。所有关于原理论的结论均相对于所列原文定理和模型的存在。本文没有独立认证两部原作。

## 结论的精度

1. **有限素数的标记轨道**。固定代数闭包、算术 Frobenius 方向和实时间单位。对每个有理素数 $p$，在 G 的曲线权重下几乎处处，整条轨道投影到时间与绝对 Galois 群后，和 T 上适当选点的投影有唯一的保基点等变同胚。一次比较决定全部有限扩张的惯性、返回和过渡映射，包含分歧和非正规扩张。
2. **更强的标记**。如果要求匹配另行指定的代数素点，G 的 `Tied.frob` 这条同余只能确定该点在一个闭正规子群下的轨道。给出其精确纤维及升格条件。进一步分类全部有限覆盖的惯性轨道函子之间的自然映射。它们自动可逆且保持 Frobenius。若两个输入标记不同，一张有限覆盖已能排除同时对齐它们的全部自然比较。
3. **群**。对具有指定分支群的两种全局数据，有限像部分及其局部限制一致。给出从全局等原到同构的条件性推论，及局部整体共轭的充要检验。尚缺将一个模型的全局标记送入另一原文唯一性定理的桥梁。
4. **向量丛**。原始高斯子对象的全域乘法和度数有两个与映射选择无关的障碍。它们排除了这个具体接口的等价。允许移动代表、取商与扭曲的范畴仍待比较。
5. **截面与交数**。在所有有限 Galois 商的共同消失函数上，截面核族作为带秩的偏序集同构。由两条显式公式还得到谱重数、有限能量条件、核度数、逐次修改的数值及分离支撑的交数一致。没有导出整个上同调、所有修改或底层几何的等价。

**读法。** 文中用 Lean 声明名指出可机验的蕴含。原文命题的应用、数域中的实现以及显式公式的分析归约有完整文字论证，仍需要独立的上游形式化接入。独立工程没有导入原文的声明摘录。新增的 [Gaussian 源码证明](SourceBridge.zh.md)直接导入了带证明的原库模块。有关已接入范围的历史说明以该页和[验收记录](Verification.md)为准。这里的“几乎处处”只在明确给定的测度上使用。

## 1. 共同观测与定理 A

令 $\Gamma=\mathrm{Gal}(\overline{\mathbf Q}/\mathbf Q)$，$P=\mathbf R\times\Gamma$。取 $T_p=\log p$。在 $p$ 的延拓 $w$ 处，写 $\Gamma_w$ 为分解群，$I_w$ 为惯性群，$r_w:\Gamma_w\to\widehat{\mathbf Z}$ 为剩余作用，令 $x\mapsto x^p$ 对应 $1$。定义

$$
S_w(j)=r_w^{-1}(j),\qquad
S_w=\lbrace (j,g):g\in S_w(j)\rbrace \leq\mathbf Z\times\Gamma,\qquad
\widetilde S_w=\lbrace (jT_p,g):(j,g)\in S_w\rbrace .
$$

$j$ 是整数，取逆给出负次数。若 $F\in S_w(1)$，则 $S_w(j)=F^jI_w=I_wF^j$。这里的 $\widetilde S_w$ 是一个闭子群，尽管整数在剩余群中稠密，时间坐标使各片分离。

G 端取满足 `Matches γ c` 的曲线 $c$ 和满射 $\gamma$。明确的记录实例是任意 `AbelianMotives.Base` 的 `B.R.curve` 和 `B.E.galois`，使用 `B.tied.isMatch`、`B.tied.surjective`。取原文的图、交叉、算术及零点公式定理。使用曲线本身的概率测度

$$
d\mu_p(v)=\mathrm{ord}_{c,p}(v)\,d\mathrm{vol}(v),\qquad
\mathrm{ord}_{c,p}(v)=\kappa_v(\mathrm{pos}^{-1}(T_p))/T_p .
$$

这里 $\kappa_v$ 是局部交叉测度，$\kappa$ 是它对体积的积分。`integral_ord` 给出归一化。特别地，不把 `Zones.primes` 的测度在 $p=2,3$ 处也当成这个测度。T 端取卷 I 的标记算术张量曲线。

**定理 A。** 对每个 $p$，对 $\mu_p$ 几乎处处的 $v$，令 $H_G=c.\mathrm{stab}(v)$。存在唯一的 $w$ 使得对任意 T 端选点 $x\in X_p$ 满足 $w(x)=w$，取 $H_T=D_p(x)$ 后有

$$
q_G(H_G)=\widetilde S_w=q_T(H_T),\qquad
q_i=(\mathrm{pos}_i,\gamma_i): Z_i\longrightarrow P .
$$

因此令 $N_i=\ker q_i$，则

$$
N_G\backslash(Z_G/H_G)\ \simeq\ P/\widetilde S_w\
\simeq\ N_T\backslash(Z_T/H_T).
$$

这里轨道是由稳定子给出的齐性空间，带商拓扑。结论没有给整个高斯测度空间赋予新的点集拓扑。配对的点 $x$ 本身未断言唯一。

### 1.1 从原文取得输入

流群有中心实截面和紧的零时间核。实截面进入全不连通的 $\Gamma$ 后平凡。于是 $\gamma$ 在紧核上满射。紧群到 Hausdorff 群的连续满同态是商映射且开，和时间直积后 $q_i$ 仍然如此。时间纤维紧，稳定子闭。G 端 `ae_over` 给出 $H_G$ 的实周期群精确为 $T_p\mathbf Z$，并给出局部支撑性质。仅有 `Arithmetic.primes` 的整除关系不足以替代这一步。T 端卷 I `thm:points` 给出全部整数片及选点满射。

写 $D=\lbrace (j,g):(jT_p,g)\in q_G(H_G)\rbrace $，$X_j=D(j)$。固定任意参考点 $w_0\mid p$，写 $Y_j=S_{w_0}(j)$。对 $j>0$ 取总测度的片 $\nu_j=\kappa|_{\mathrm{pos}=jT_p}$，总质量是 $T_p$。用到两个方向不同的支撑事实。

* $X_j\subseteq\gamma(\mathrm{supp}\nu_j)$。对总测度的定义应用测度核的几乎处处性质，对可数个 $p,j$ 一起取满测集。于是对几乎每个 $v$，$\kappa_v$ 在该时间片上几乎处处落入总片支撑。任一正次稳定子元素 $z$ 非单位，局部支撑律令它属于 $\mathrm{supp}\kappa_v$。在其邻域中去掉单位，时间差限制在 $(-T_p,T_p)$，其余支撑点都在同一片。故 $z$ 在总片支撑的闭包中，而支撑已闭。这也正是 G 的 `Conductors/Main.lean` 在构造 `AllPrimes` 时所证的中间事实。
* $\gamma(z)$ 对 $\nu_j$ 几乎处处属于 $X_j$ 的共轭并。对任一具有上述长度的 $v$，`orbits_point.le_measure` 与 `weight_one` 给稳定子该片的共轭并至少 $T_p$ 的总质量。该并紧，包含于总时间片，`total_level` 给总质量正好为 $T_p$。这是 `ae_conj_period` 证明中使用的测度不等式。

第二条单独不能反推第一条。第一条的满测集在测试任何覆盖之前已选好。

对任意开子群 $U\leq\Gamma$，令 $E=\overline{\mathbf Q}^U$，$T_U(g)=\#\mathrm{Fix}(g;\Gamma/U)$。它有界、非负且局部常值。G 的 `Matches.setting`、`reciprocal_field` 和 `Setting.terms` 给出

$$
\int T_U(\gamma z)\,d\nu_j(z)=
\Lambda_E(p^j)=T_p\sum_{\mathfrak p\mid p,\ f_{\mathfrak p}\mid j} f_{\mathfrak p}.
\tag{1}
$$

在 `reciprocal_field` 中用未分歧公式建立的是余有限素数的互反性。`Setting.compare` 用谱刚性过渡到所有素数，再用 `terms` 的平凡本原 Hecke 特征。最后一项来自 `mangoldt_one`，每个素理想幂的贡献是 $\log N\mathfrak p$。分歧时不能在这里改用全体嵌入上某个 Frobenius 的固定点数。

右侧除以 $T_p$ 正是 $F^j$ 在 $I_{w_0}\backslash(\Gamma/U)$ 上的固定点数。确实，每个局部因子的最大未分歧子域有 $f_{\mathfrak p}$ 种剩余嵌入，每种之上的 $e_{\mathfrak p}$ 个延拓是一个惯性轨道，算术 Frobenius 循环置换这 $f_{\mathfrak p}$ 个轨道。某轨道被固定，当且仅当存在 $u\in I_{w_0}$ 使 $uF^j$ 固定该轨道内的一张片。

定义 $\mathrm{Hit}(X,U)$ 为 $X$ 有元素固定 $\Gamma/U$ 的一张片。由前两条支撑事实、非负性及开支撑，式 (1) 严格正当且仅当 $\mathrm{Hit}(X_j,U)$。另一端正性等价于 $\mathrm{Hit}(Y_j,U)$。故一切开子群的测试相同。Lean 证明位于 `positive_trace`、`hit_iff_return`、`SliceInput.toTrace`。至此没有假设任何 G 端的点处惯性群等于 $I_w$。

### 1.2 用圆分特征区分有限共轭类

固定连续有限商或有限观测 $t:\Gamma\to Q$，令 $n=|Q|$，$m=(p^j)^{2n}-1$。该模数与 $p$ 互素，$p^j$ 在模 $m$ 单位群中的阶恰为 $2n$，因为更小正幂与 $1$ 的差严格介于 $0$ 与 $m$ 之间。取模 $m$ 圆分特征 $c$，记 $b=p^j\bmod m$。`Setting.cyclotomic` 及开纤维把几乎处处的等式延伸到 $X_j$，而未分歧圆分扩张给 $Y_j$ 同一值。

对 $x\in X_j$，用开子群

$$
V=(t,c)^{-1}\langle(t(x),b)\rangle .
$$

$X_j$ 命中 $V$，所以某 $y\in Y_j$ 有 $aya^{-1}\in V$。设对应幂为 $d\in\mathbf Z$，则 $b^d=b$，从而 $n\mid d-1$，故 $t(aya^{-1})=t(x)$。反向同理。有限观测可以取直积，紧集与集外点可由单个有限观测分离。$Y_j$ 的共轭并是紧集，因此

$$
\Gamma\cdot X_j=\Gamma\cdot Y_j\quad(j>0)
\tag{2}
$$

其中点号表示共轭。Lean 中用到 `clock_order`、`clock_period`、`support_const`、`Clock.detect` 和 `TraceData.recover`。

还有定量结论。在 $c=b$ 上，$T_V$ 等于指定有限共轭类的指示函数乘以正整数 $T_V(x)$。同类时可用平移配对固定片，不同类时上述幂论证排除固定片。取 $X_j$ 中的代表就覆盖了所有可能的类，其余类双方质量皆零。由惯性平均投影计算，$T_U$ 在 $F^jI_{w_0}$ 的 Haar 概率下的均值就是惯性轨道的固定数。式 (1) 因而给出 $\nu_j/T_p$ 与这一 Haar 概率在所有有限共轭类上的等质量。`class_mass` 证明了从置换积分恢复共轭类积分的步骤。总交叉测度还满足 `Energy.Crosses.conj`，故其投影本身就是后者的共轭平均。这里没有推出每个 $\kappa_v$ 都是 Haar 测度。

### 1.3 分离延拓的 Kummer 引理

**引理。** 给定不同延拓 $w,v$ 和 $j>0$，存在整数 $r>0$、包含一切 $r$ 次幂的开正规子群 $N$ 和 $N$ 上的特征 $\chi$，使得在 $N\cap S_u(rj)$ 上 $\chi$ 的值只可能恒为 $\delta\ne1$ 或恒为 $1$，在 $w,v$ 两处分别取这两个值。

选有限 Galois 扩张 $E_0$ 分离两点，取奇素数 $\ell\nmid pj[E_0:\mathbf Q]$，令 $E=E_0(\mu_\ell)$、$r=[E:\mathbf Q]$、$N=\Gamma_E$。由于 $[E:E_0]\mid\ell-1$，$\ell\nmid rj$。$E$ 上 $p$ 的剩余次数 $f$ 处处相同且整除 $r$。拉格朗日定理给每个 $g$ 有 $g^r\in N$。这一步对于分歧情形必需，单知剩余次数为 $rj$ 不能排除在 $E$ 上有非平凡惯性。

记 $q=p^f$。约化在 $\mu_\ell$ 上单射，故 $\ell\mid q-1$。用中国剩余定理取 $\alpha\in\mathcal O_E$，在 $w_E$ 处为剩余乘法群的生成元，在其余所有 $p$ 上方素点为 $1$。取 $\beta^\ell=\alpha$。在 $N$ 上 $\chi(g)=g(\beta)/\beta$ 是取值于 $\mu_\ell$ 的同态。对 $g\in N\cap S_u(rj)$，在 $u$ 处约化得

$$
\overline{\chi(g)}=\bar\beta^{p^{rj}-1}
=\bar\alpha^{(q-1)/\ell\,(1+q+\cdots+q^{rj/f-1})}.
$$

在 $w_E$ 上最后的等比和模 $\ell$ 等于 $rj/f\ne0$。因此对应唯一的非平凡 $\delta\in\mu_\ell(E)$，且只依赖 $E$ 中的素点。其他素点取 $1$。不需要这些 $g$ 在 $E(\beta)$ 上无惯性。`ResidueInput.marker` 由约化数据推出引理的群论形式，包括特征的乘法性。此记录中的乘法群可取在所有 $p$ 上方均为单位的代数数。对 $N$ 外元素定义的函数值不承担同态要求。

### 1.4 从共轭并恢复单一标记

首先，若 $x$ 同时属于 $S_w(j),S_v(j)$，则 $x^r$ 使引理矛盾，故 $w=v$。其次由式 (2)，任意 $x,y\in D(1)$ 各属于某 $S_w(1),S_v(1)$。若这两个点不同，取引理的 $j=1$。于是

$$
a=x^r y^r\in D(2r)\cap N,\qquad \chi(a)=\delta .
$$

式 (2) 使 $a\in S_u(2r)$。取 $s\in S_u(1)$，则 $a(s^r)^{-1}$ 和 $s^r$ 都属于 $N\cap S_u(r)$。因此 $\chi(a)$ 为 $\delta^2$ 或 $1$，均不等于 $\delta$。所以全部首次返回属于同一个 $w$。次数一的片非空，取其中 $F$。同次相除给 $D(0)\subseteq I_w$，再乘 $F$ 的整数幂就有 $D\leq S_w$。对应 `unique_place`、`same_place`、`first_suffices`。

反向包含需要独立论证。设 $H=D(0)$，固定有限观测 $t$，令 $j=|Q|$。对 $i\in I_w$，式 (2) 给某 $a$ 使 $aF^jia^{-1}\in D(j)$。正次标签的唯一性迫使 $a$ 固定 $w$。分解群模惯性由 $F$ 拓扑生成，故在此有限观测下可写 $t(a)=t(F^n u)$，其中 $n\in\mathbf Z$、$u\in I_w$。这来自有限离散商中稠密像即满像。$t(F^j)=1$，且 $F$ 正规化 $H$，所以 $t(u i u^{-1})\in t(H)$。

有限群 $t(I_w)$ 因而被子群 $t(H)$ 的共轭覆盖。若真子群有 $d>1$ 个左陪集，在每个陪集选一个代表并共轭该子群，所得 $d$ 个集合大小之和等于全群大小，却至少把单位重复计算了 $d$ 次。不可能覆盖。故有限像相同，$H$ 紧闭，再用有限观测分离得 $H=I_w$。这也恢复了负次片和完整标记群。对应 `no_proper_conjugate_cover`、`inertia_at_level` 和 `reconstruct`。

最后，对任意满商同态 $q:Z\to P$ 和子群 $H$，两个陪集在 $\ker q$ 的同一轨道中，等价于其代表的像在 $P/q(H)$ 相等。两条复合映射都是商映射，故诱导同胚。保基点和等变性在传递作用下保证唯一。`measured_comparison` 把支撑、正性、圆分标量、局部算术数据和 T 端的已知片结论组合起来。其量词中没有 G 端局部群等于 $S_w$ 的条件。

## 2. 覆盖相容与标记的精确边界

### 2.1 一次重建控制整个塔

用 $P/\widetilde S_w$ 的基点给各覆盖取坐标。对任意有限连续左 $\Gamma$ 集 $A$，在 $a,b\in A$ 间保留所有箭头

$$
a \xrightarrow{(j,g)} b \quad\Longleftrightarrow\quad
g\in S_w(j),\quad ga=b.
$$

合成与逆由同一群律给出。对任意等变映射原样保留标签就得到函子，自然性对复合严格成立。任意场嵌入给出的映射都包括在内，例如 $\Gamma/U\to\Gamma/V$ 可写为 $kU\mapsto kaV$，条件为 $U\subseteq aVa^{-1}$。在纤维积中要求两个分量共用相同的 $(j,g)$。先忘掉标签再分别选择两个提升可能破坏纤维积。`arrow_comp`、`arrow_inverse`、`arrow_natural`、`arrow_prod`、`common_label` 在任意作用集上证明这些事实。这里比较的是由 $D$ 得到的作用群胚。原群中被投影消去的自同构没有放回去。

次数零的连通分支集合为 $I_w\backslash A$。正一次作用是 $[a]\mapsto[Fa]$，换提升无影响，且对一切等变映射自然，见 `step_independent`、`step_mul`、`step_natural`。正号可直接核对。令 $U=\Gamma_E$，在时刻零用 $(0,k^{-1})\widetilde S_w$ 表示片 $kU$ 的位置，时间 $T_p$ 后右乘稳定子元素 $(T_p,F)^{-1}$，代表是 $(0,k^{-1}F^{-1})$，恰对应 $FkU$。把尺度变量 $s>0$ 乘以 $p^j$ 后实时间增加 $j\log p$，见 `scale_frobenius`。

按 1.1 的局部计算，惯性轨道大小是 $e_{\mathfrak p}$，该轨道在首次返回置换下的最小周期是 $f_{\mathfrak p}$，实周期为 $\log N\mathfrak p$。在嵌套域中取同一张提升，两级相应的比值给相对分歧指数和剩余次数。比如二次域中，惰性情形有两个单点轨道且互换，分歧情形只有一个两点轨道且返回时间为 $T_p$。这一结论使用所有有限覆盖在同一 $\Gamma$ 中的标记。对任意互不相关的几何覆盖，没有从迹推出它恰好是某个这样的覆盖。

### 2.2 另行指定的代数点

设 $J_p$ 是所有 $p$ 上方惯性群生成的闭正规子群。这是 G 的 `Motives.inertia p`。局部 $I_w$ 一般远小于它。设 $f\in S_w(1)$。对另一个 $p$ 上方延拓 $v$，有精确判别

$$
(\exists a\in S_v(1),\ a^{-1}f\in J_p)
\quad\Longleftrightarrow\quad v\in J_p\cdot w .
\tag{3}
$$

若 $v=nw$ 且 $n\in J_p$，可取 $a=nfn^{-1}$。反向若两点在不同轨道，则在 $J_p$ 的不动域上限制不同。理由是同一限制的延拓在该不动域的绝对 Galois 群下传递，亦可由有限层传递性和紧性得到。选一个分离它们的有限 Galois 子扩张 $E_0$，此扩张在 $p$ 处未分歧。引理 1.3 所用 $E=E_0(\mu_\ell)$ 在 $p$ 处仍未分歧。$\alpha$ 在 $p$ 上方都是单位，$\ell\ne p$，所以多项式 $X^\ell-\alpha$ 的剩余根都是单根，局部只需未分歧扩张即分裂。于是 $J_p\leq\Gamma_E$，且上述连续 Kummer 特征在 $J_p$ 上平凡。若左侧成立，$f^r,a^r$ 在此特征下必须相同，与标记引理矛盾。`weakMark_iff` 形式化了分离条件下的双向论证。

**歧义确实存在。** 选一个 $p$ 完全分裂的二次域，例如取非平方正整数 $d\equiv1\bmod 8p$，用 $\mathbf Q(\sqrt d)$。这样的整数存在，因为等差数列的计数线性增长而平方数计数仅为平方根量级。局部平方性由 Hensel 引理得到。记两素点为 $P,Q$。用中国剩余定理取元素在 $Q$ 的赋值为 $1$，在 $P$ 处足够接近 $1$ 而为局部平方。添加其平方根给一个在 $Q$ 全分歧、在 $P$ 分裂的二次扩张。某个 $Q$ 上的绝对惯性元素在此二次扩张上非平凡，因而交换 $P$ 上两点。取 $w$ 在 $P$ 上，该元素属于 $J_p$ 却移动 $w$。这说明同余检验本身不单射。它没有说明这些选择都能扩充为满足 `Base` 的所有其他结构的数据。

在 `Tied.frob` 实际适用的 $p\ge5$、权重相合且 `Zones.Selects` 选取 $p$ 上方代数点时，式 (3) 给出能直接保证的相容性。对更强要求有简单的充要条件

$$
v=w\quad\Longleftrightarrow\quad f\in\Gamma_v .
$$

充分性可由 $f$ 在所有素于 $p$ 的单位根上作用为 $p$ 次幂推出。若 $f$ 固定 $v$，则 $r_v(f)-1$ 被 $p$ 在每个上述模数中的阶整除，1.2 的模数使它在 $\widehat{\mathbf Z}$ 中为零。再用正次数唯一性。`fixed_mark` 用有限层逼近证明了此推论。对 $p=2,3$ 本文仅作基于 $\mu_p$ 的比较，未擅自延长 `Tied` 中的量词。

### 2.3 不预设 Frobenius 相容的自然映射分类

以下定理解决换一种比较能否消除标记障碍的问题。将范围固定在**同一个**有限连续 $\Gamma$ 集范畴，态射为所有 $\Gamma$ 等变映射。它包含正规及非正规数域的嵌入集、它们的有限不交并与乘积。固定 $\overline{\mathbf Q}$ 和这个指标范畴，允许在每一层重新编号。对任一有限素点的延拓 $w$，写

$$
\mathcal B_w(A)=I_w\backslash A,\qquad
\mathcal B_w(k)[x]=[k(x)].
$$

这里暂时遗忘了时间、Frobenius、各轨道的大小和实际的箭头标签。一个自然映射 $\eta$ 的分量仅要求是集合映射。特别不假设单射、满射、可由群元素表示或已经相容于返回。

**定理 A′。** 对有限素点上任意两个延拓 $w,v$，有典范双射

$$
I_v\backslash\lbrace a\in\Gamma:aw=v\rbrace
\ \longrightarrow\
\mathrm{Nat}(\mathcal B_w,\mathcal B_v),
\qquad [a]\longmapsto\big([x]\mapsto[ax]\big).
\tag{3a}
$$

因此不同有理素数上不存在这种自然映射。同一有理素数上所有这样的自然映射都是同构，且自动与算术 Frobenius 及其全部整数次幂相容。自同构群为 $\Gamma_w/I_w\simeq\widehat{\mathbf Z}$。指定有限多个覆盖，任意自然自同构在这些覆盖上同时等于算术 Frobenius 的某一个共同整数次幂。整塔一般需要完备整数指数。

**第一步，提取同一群元素。** 先对任意紧且有限商分离点的群 $G$ 和闭子群 $H,K$ 做证明。记 $\mathcal B_H(A)=H\backslash A$。给定 $\eta:\mathcal B_H\to\mathcal B_K$，对每个有点的有限连续作用集 $(A,x)$ 取

$$
C_{A,x}=\lbrace a\in G:\eta_A[ x ]_H=[ax]_K\rbrace .
$$

这是闭集，因为作用到有限集的轨道映射局部常值。由 $Gx\hookrightarrow A$ 的自然性，像可在 $Gx$ 中取代表，故非空。当 $H,K$ 为闭子群时，它们在紧群中都是紧的。给定有限多个 $(A_i,x_i)$，在其乘积取元组 $(x_i)$。此元组得到的任一代表由投影的自然性同时适用于所有 $(A_i,x_i)$。紧性给出一个公共的 $a$。空作用集上的映射唯一，无须选点。若只从传递作用集开始，有限集是其各个轨道的不交并，轨道嵌入唯一确定分量且等变映射将每个轨道送入单个轨道，因此同样适用。见 §2.3 所用的 [Rigidity.lean](Rigidity.lean) 中的 `BranchMap.one_point`、`common_probe`、`BranchMap.global_element`。

**第二步，确定剩余自由度。** 对任意 $b,c\in G$，

$$
(\forall A,x,\ [bx]_K=[cx]_K)\quad\Longleftrightarrow\quad bc^{-1}\in K .
$$

充分性直接成立。必要性在有限商的左正则作用取单位元，即知 $bc^{-1}$ 在每个有限商的像都属于 $K$ 的像。紧集与集外点可用一个有限商分离，故 $bc^{-1}\in K$。代入 $b=ah,c=a$ 和 $h\in H$ 得 $aHa^{-1}\le K$。反过来这个包含关系保证 $[x]_H\mapsto[ax]_K$ 良定义且自然。于是全部自然映射的参数正是 $K\backslash\lbrace a:aHa^{-1}\le K\rbrace $。这一步也证明两个代表给同一自然映射当且仅当相差目标惯性的左乘。形式化见 `same_branches`、`BranchMap.same_map`、`BranchMap.carries`、`induceBranch` 和 `BranchMap.classify`。

**第三步，算术惯性群之间没有严格包含。** 若 $w\ne v$，选有限 Galois 扩张 $E/\mathbf Q$ 使 $P=w|_E$ 与 $Q=v|_E$ 不同。不同有理素数时可直接取 $E=\mathbf Q$。在 $\mathcal O_E$ 中选 $\pi\in P\setminus P^2$，取整数 $m>2\mathrm{ord}_Q(2)$。由中国剩余定理可取

$$
d\equiv\pi\pmod {P^2},\qquad d\equiv 1\pmod {Q^m}.
$$

于是 $X^2-d$ 在 $P$ 处为 Eisenstein 多项式，给出全分歧二次扩张。在 $Q$ 处对近似根 $1$ 用 Hensel 引理，因 $\mathrm{ord}_Q(1-d)>2\mathrm{ord}_Q(2)$，多项式在 $E_Q$ 完全分裂。这个选择也涵盖剩余特征 $2$。令 $\beta^2=d$，$N=\Gamma_E$，取 $N$ 作用在两根上。$I_w\cap N$ 是 $E$ 在 $P$ 处所选延拓的绝对惯性群，映到 $\mathrm{Gal}(E(\beta)/E)$ 的像是全部二阶群，故有元素交换两根。另一方面 $I_v\cap N$ 固定两根。此处用到有限 Galois 塔中惯性限制满射，取逆极限时对相容提升用紧性，参见 [Stacks Project 引理 0BU7](https://stacks.math.columbia.edu/tag/0BU7)。因而 $I_w\not\subseteq I_v$。交换两点同理。

这正是 `SplitWitness` 的数域构造。抽象地，如果允许任意作用集，`HasSplitWitnesses` 与不同点惯性不相包含等强，后者可取 $N=G$ 在 $G/I_v$ 上作用并选单位陪集反推前者。故不能把该输入当成无条件的群论事实。上面的二次扩张证明独立于自然映射和两条曲线，也没有用到 G 端的未知稳定子。Lean 验证 `inertia_antichain` 及其后的推论，数域实例仍为文字证明。

**第四步，推出全部结论。** 现在令 $H=I_w,K=I_v$。由 $aI_wa^{-1}=I_{aw}$，第三步把第二步的包含关系化为 $aw=v$，得到式 (3a)。反向映射由 $a^{-1}$ 给出。若 $f\in S_w(j)$，则 $afa^{-1}\in S_v(j)$，后者在惯性轨道上的作用与任意选取的同次提升相同。因此每个分量均与所有返回相容。同一 $p$ 上延拓之间的传递性给出存在性。复合对应代表元相乘，故自同构群由剩余作用给出上述同构，两个标记之间所有比较构成其主齐性空间。令 $a\in\Gamma_w$，对一组有限覆盖把置换表示取直积，分解群模惯性是拓扑循环群，故可同时找到 $n\in\mathbf Z$、$u\in I_w$，使得 $a$ 和 $F^nu$ 在这个直积上的作用相等。作用于惯性轨道后只剩 $F^n$。若每层都可使用同一整数，自同构在式 (3a) 中必对应那个整数，故不可能表示 $\widehat{\mathbf Z}\setminus\mathbf Z$ 中的元素。形式化见 `carries_place`、`branch_parametrization`、`branch_rigidity`、`transport_step`、`transport_bijective`、`common_observation` 和 `finite_power`。

两条独立核对如下。

* 若从一开始就要求保持首次返回，给定 $f\in S_w(1),g\in S_v(1)$，第一步的 $a$ 满足对一切 $A,x$ 有 $[afx]_{I_v}=[gax]_{I_v}$。由第二步 $af(ga)^{-1}\in I_v$，即 $afa^{-1}\in S_v(1)$。第 1 节正次数唯一性立即给出 $aw=v$，无须再使用第三步的二次扩张。见 `forced_by_step`。
* 不同有理素数 $p,q$ 的情形只需一张二次覆盖。取上面在 $p$ 全分歧、在 $q$ 分裂的二次域。非平凡域自同构诱导两张片的对换，它在源端唯一惯性轨道上有不动点，在目标端两个单点轨道上没有不动点。自然性已不可能。见 `no_branch_map`。

**指定标记的同时比较。** 假设 G 端重建点是 $w$，另行给出的点是 $u$，T 端要求两个点都对应 $v$。固定任意自然映射 $\eta:\mathcal B_w\to\mathcal B_v$，以 $\pi_z:A\to\mathcal B_z(A)$ 记轨道投影。下面三者等价。

1. $u=w$。
2. 有代表 $\eta$ 的同一个 $a$ 把 $u$ 送至 $v$。
3. 对每个有限覆盖 $A$ 都有某个集合映射 $k_A:\mathcal B_u(A)\to\mathcal B_v(A)$ 使 $k_A\pi_u=\eta_A\pi_w$。

前两条等价由式 (3a) 及群作用的可逆性。第一条显然给第三条。若 $u\ne w$，取 $b\in I_u\setminus I_w$，在某个有限商 $Q$ 中 $b$ 的像仍不在 $I_w$ 的像中。取 $Q$ 的左正则作用，单位元和 $b$ 的像在 $u$ 下同轨而在 $w$ 下不同轨。$\eta_Q$ 为单射，故这一个有限覆盖就排除第三条，即使允许 $k_A$ 任意选取且彼此不要求相容。见 `independent_mark_test`、`finite_branch_witness` 和 `square_criterion`。

这给出了与比较映射选择无关的结论。若 $u\ne w$，在这个同时标记的图表中换任何自然比较都不能消除差异。式 (3) 的弱检验允许这样的不同点，但尚未证明满足完整原理论全部条件的数据中确实出现了它们。若不要求同一张片的两个轨道投影相容，让两套标记各自独立更换坐标，则同一 $p$ 上总可分别找到同构。定理也没有分类任意改变指标范畴或不保留算术覆盖的几何等价。

## 3. 定理 B，有限像与全局群

**有限像。** 若 $Z\to\Gamma$ 为商同态且核为单位连通分支，则任意进入离散群的连续同态在该核上平凡，故沿商唯一连续下降，见 `discrete_descent`。对开场子群的原像亦然，因其包含原来的单位分支且两者的单位分支相同。于是两侧的有限连续作用范畴在每个数域上都由 $\Gamma_E$ 给出，限制、共轭、有限集乘积和有限像表示的张量积都相容。态射只需检验在满射像上的等变性。G 的 `Cover.Carries` 所给 `Datum` 用 `Same.ker`，T 的同时标记曲线用卷 X `setting:weil`。G 的紧分裂与满性保证商拓扑，实因子被 Galois 投影消去。这一结论不把任意 `Base.E` 自动升级为带朗兰兹数据的绝对覆盖。

对这两种群数据，有限处在 $\mathbf R\times\Gamma$ 上的局部映射都是 $(\sigma,c)\mapsto(j\log p,\sigma)$，其中 $\sigma\in S_w(j)$，Deligne 的紧因子消失。实处在 Galois 商上只留下复共轭。这里对齐选点与范数约定，G 的 `Splitting.Frobenius` 用次数 $-1$，必须在两边同时取逆才能和本文正次约定相配。没有把 `Same.gal` 中的余有限比较替换成两个给定满射逐点相等。

### 3.1 一个条件性的全局提升

设两侧都已实现 G 的 `Datum.IsLanglands`，带与各自实时间、Galois 标记一致的 `Splitting`。在此额外条件下，G 的 `Close.Gr.Uniqueness` 给出 `Isogenous`。令 $K$ 为紧因子，$D=\overline{[K^\circ,K^\circ]}$，$\mathcal M$ 为 $D$ 的极大真闭正规子群族。需要消去的群是

$$
\mathrm{Flat}(K)=Z(K^\circ)\cap D\cap
\bigcap_{M\in\mathcal M}\overline{[D,M]}.
$$

T 的卷 X `global:kernel` 给 $D=\prod_{\lambda}D_\lambda$，各因子为紧单连通简单 Lie 群。对每个坐标取 $M_\lambda$ 为投影到 $D_\lambda/Z(D_\lambda)$ 的核。商是无中心连通简单紧 Lie 群，其闭正规子群的 Lie 代数为零或全部，前者离散正规故中心化，后者整个群。所以 $M_\lambda\in\mathcal M$。$[D,M_\lambda]$ 的第 $\lambda$ 坐标为单位，闭包仍如此，所有坐标分离点。因此 T 端的 Flat 平凡。G 的 `Isogenous` 包含两端缺陷同时平凡的等价式，故给出两紧因子在 $\Gamma$ 上的拓扑群同构。与时间恒等映射相乘即得全局同构。Lean 的 `flat_vanishes`、`lift_isogeny` 验证此归约。

这个同构继承 `Adapted` 中的 `Keeps`。对每个无小子群的目标观测，除依赖该观测的有限多个素数之外相应共轭类匹配。要将此条件性结论应用于原模型，尚须核对 `Laws` 中全部自守和解析公理，包括每个数域上的参数、无分歧兼容、无穷处符号、完备函数与 Artin 条件。另一条路线是把 G 数据实现成 T 的同时标记曲线并接好所有 Weil 投影，才能套用卷 X `thm:global`。两条路线的桥梁均未由本文得到。

### 3.2 局部嵌入的共同共轭元

给定全局同构以后，固定紧的允许共轭元集合 $C$。若对每个局部输入有限列表，存在一个元素同时共轭列表中的所有值，则对整个局部群存在同一个共轭元。每个等式定义 $C$ 中的闭集，结论就是有限交性质。亦可把输入和分离点的商坐标组成联合指标。见 `joint_test`、`simultaneous_conjugacy`。若严格要求几个素数共用一个共轭元，也必须把这些素数放在同一个指标系内。

逐元素共轭或逐表示角色相同不足以代替此检验。取 Klein 四元群作用在六点上，一边为正则轨道加两个不动点，另一边为三个不同指数二子群的陪集作用之并。两个作用忠实，每个非单位元素的循环型都是两个换位和两个不动点。整群的公共不动点数却是 $2$ 与 $0$，即使任意重排源群也无整体共轭。`LocalExample.actions`、`separate`、`no_joint` 直接验证。这里只对逐元素测试给出反例，未构造两部原理论的反例。

## 4. 定理 C，向量丛的数值结构与两项障碍

在 G 的原始子对象上取 $r(F)=\mathrm{rk}(\mathrm{sat}F)$ 和 $d(F)=-\mathrm{height}(F)$。区间 $F'\leq F$ 给秩差和度数差。这一符号由 G 的 `H0` 和 `H1` 确定。对满足 `Apart` 且饱和对象独立的代表，`sat_product`、`height_product` 和 `rk_tens` 给出

$$
(r,d)(F\boxtimes G)=(r_F r_G,\ r_F d_G+d_F r_G).
$$

这和 T 卷 I 的丛张量律一致。`independent_product` 验证负号和乘法。它不足以给出代表无关性、态射空间上的等价、结合与对称相容性。

**第一项障碍。** 把 G 的原始全域 `Sheaves.product` 直接作为张量运算，则不存在保持秩并将所有这些乘积送往 T 的丛张量积的映射，即使只要求乘积在同构意义下对应。取曲线自带的 $X=\sigma.T(1,1/2)$，$F=\mathrm{sheaf}(X)$。`const_T`、`Constants.neutral`、`rk_T` 与 `sat_sheaf` 给 $X$ 为中性丛且 $r(F)=1/2$。若 `Apart F F` 失败，原始乘积按定义为底，秩为零。若成立，饱和为 $X.\mathrm{tens}(X)$。在单元素行列集上 `left` 与 `right` 都是同一个 $X$ 的重编号，两者取交仍为它，秩为 $1/2$。这两种数值都不等于 $1/4$。Lean 的 `raw_tensor_no_map` 从单坐标饱和与取交规则排除所有这样的映射，单元素与常量切片的实现依据见原文索引。

**第二项障碍。** 原始子对象全有 $d\le0$。因为 $F\le\mathrm{sheaf}(\mathrm{sat}F)$，饱和相同，增大此类子对象使高度非增，且饱和代表的高度是非负的 $\mathrm{ht}$。G 的 `Sheaf.height_nonneg` 已证明这个结论。T 的 $\mathbf 1_v[s]$ 在 $s>0$ 时度数 $n_vs>0$。所以这类原始对象不能按上述度数本质满射到全部 T 丛。见 `raw_nonnegative`、`positive_twist_obstruction`。两个反证对所有保指定不变量的映射同时有效。它们未排除移动到独立位置后再取乘积、准许区间商和扭曲、或从 G 的上游张量范畴出发的比较。

### 4.1 截面秩究竟恢复什么

给 $F'\leq F$，令 $S$ 是区间内 $G$ 的数值对 $(r(G)-r(F'),d(G)-d(F'))$ 的集合。则

$$
H^0(w)=\sup_{(r,d)\in S}(d+wr),\qquad
H^1(w)=H^0(w)-d(F)+d(F')-w(r(F)-r(F')).
$$

这是 G 定义的重写。T 的容量也是同一支撑函数的形式。若 $S$ 包含 $(0,0),(R,0)$，所有点都满足 $0\le r\le R,d\le0$，则容量恰为 $R\max(w,0)$。对实际截面秩要满足 G 的 `Sections.Dom`、宽度范围及 T 的水平对象等适用条件。此处 $H^1$ 是数值余项，不能据此断言识别了两个上同调对象。

更精确地，在有限斜率支集 $S$ 上令 $C_m(w)=\sum_{s\in S}m_s(w+s)_+$，缺少的斜率补零。则

* 全实轴容量相同，当且仅当每个斜率的权重相同。
* 非负半轴容量相同，当且仅当所有负斜率权重、总秩 $\sum m_s$ 与总度数 $\sum s m_s$ 分别相同。

在 $-s$ 取足够小的对称步长 $\epsilon$，二阶差分为 $\epsilon m_s$，其余项在该区间线性。非负半轴只能在 $s<0$ 时保证这个检验。充分大的两个宽度确定末端直线的斜率和截距。反向将已知负斜率项与剩下的线性项相加即可。例子 $\lbrace 1,3\rbrace $ 与 $\lbrace 2,2\rbrace $ 在非负半轴相同，在 $-2$ 处为 $1$ 和 $0$。见 `all_widths`、`nonnegative_widths`、`missing_negative`。该分类适用于已经给出有限斜率公式的对象，不假定所有对象具有有限斜率支集。

## 5. 定理 D，所有有限层上的截面核与消失条件

取有限 Galois 扩张 $E/\mathbf Q$，$Q=\mathrm{Gal}(E/\mathbf Q)$，写 $P_Q=\mathbf R\times Q$，$R(x,g)=e^x$，测度 $dx\,dg$ 使用有限群的概率 Haar 测度。消失函数 $A$ 是有界、非负、Borel、时间支撑有界的函数，按几乎处处相等取商。写

$$
\mu(A)=\int A,\qquad \nu(A)=\int R A .
$$

取 $P$ 上一切通过这种有限层的函数，以共同细化解释它们的偏序与运算。两侧都从各自运动群拉回这些函数。G 的体积在单位时间板归一，实时间和紧相位分裂后为 Lebesgue 测度乘 Haar 概率。T 亦如此。满同态把紧 Haar 概率送往 Haar 概率，故质量、加权质量、逐点最大、正时间平移以及反转 $A^\vee(z)=R(z)^{-1}A(z^{-1})$ 的公式同时相容。这里比较的是抽象运动坐标，未把额外指定的算术点和任意测试区域等同。

G 端取图除子核 $K^G_k(A)=c.K\,k\,(A\circ q_{G,Q})$。T 端取相同标记有限商上的带核 $K^T_k(A)$，数值均用原文归一化单位。每个宽度固定一个呈现，比较共同细化时先拉回到同一呈现。对实宽度 $0\le w\le k$，G 端用核与 $\sigma.T(k,w)$ 的交。G 的 `DivisorKernels`、T 的 `level:mask` 与 `level:finite-cost` 给出

$$
r(K^i_w(A))=(w-\mu(A))_+,\qquad
K^i_w(A\vee B)=K^i_w(A)\cap K^i_w(B).
\tag{4}
$$

由此一切有限交的秩相同。若只在不同呈现间有拉回的数值相容，式 (4) 给出由函数标记的核族比较，不把不同环境的子空间直接相等。零距离代表给同一核，可由两边的距离上界或交秩公式推出。

**偏序恢复。** $\mu$ 在模零的非负函数上严格单调。$A\le B$ 当且仅当对所有正整数 $k$ 有 $K_k(B)\le K_k(A)$。反向取 $k>\mu(A\vee B)$，由取交公式得到 $\mu(A\vee B)=\mu(B)$。因此两边由所有宽度组成的核族都是共同函数偏序的反序嵌入，其像之间有唯一按函数配对的序同构，保持每个宽度的秩，三个呈现之间严格满足复合律。对宽度 $k\ge\mu(A\vee B)$ 还有

$$
r(K_k(A))+r(K_k(B))-2r(K_k(A)\cap K_k(B))
=2\mu(A\vee B)-\mu(A)-\mu(B)=\|A-B\|_1 .
$$

`Windows`、`order_recovery`、`profileIso`、`profileIso_comp` 和 `wide_distance` 形式化了抽象推论，`mass_l1` 处理有限单元情形。式 (4) 的秩和交运算在有限细化上兼容，所以可对有限层的直接极限应用同一结论。这里只构造了由消失函数生成的核族的同构。

还有一个依赖选择的有限子例。用有限多个素数的 $\mathrm{ord}_{c,p}$ 作非负基函数。G 的 `PrimeCrossings` 给出互不相交、积分一和正倍数的正则性。`VanLaws` 对应的截面核满足式 (4)。T 上任选等量彼此不交的质量一测试区域，以其指示函数配对，得到非负系数锥的同一距离和偏序。此例不赋予区域内在的素数标签。

## 6. 定理 E，有限标记层的谱、度数与交数

这里给出一条不需要第三阶段全局群同构的路线。它利用有限像表示的显式公式。所有等式都用相同的概率 Haar、实时间和正号傅里叶变换。在 T 端取卷 I `thm:tower` 给出的 $Q$ 标记层，G 端用 `Matches.setting` 得到的谱 $m_G$。对 $Q$ 的不可约酉表示 $\rho$ 写 $\chi=\mathrm{tr}\rho$，下文省略 G 端的拉回符号。记 $N^T_\rho$ 为 T 的原子谱。

**断言。** 对所有 $t\in\mathbf R$，

$$
m_G(\chi,-t)=N^T_\rho\lbrace t\rbrace .
\tag{5}
$$

对第 5 节中有下半连续代表的有界消失函数 $A$，两侧的有限能量条件等价。若满足，且 $\mu(A)<w\le k$、$k$ 为正整数，则

$$
\mathrm{ht}_G(K^G_k(A)\cap\sigma.T(k,w))=
h^T_w(A)=-d_T(K^T_w(A)).
\tag{6}
$$

T 的度数取原文的饱和代表和归一化单位。两端对一般 Borel 函数仍有第 5 节的秩比较。这里没有把 G 的有限能量等价判据延伸到超出 `IsOpenProfile` 的范围。

### 6.1 平移显式公式，逐个辨认原子

对实值 $h\in C_c^\infty((0,\infty))$ 写 $\widehat h(t)=\int h(y)e^{ity}dy$，取 $\varphi(y)=e^{-y/2}h(y)$。将拉回的 $\chi$ 和 $\varphi$ 代入 G 的 `Zeta.explicit_irr`，利用 $\gamma$ 满射保持不可约性，得到

$$
\sum_t m_G(\chi,-t)\widehat h(t)=
a_\rho\int 2\cosh(y/2)h(y)\,dy
-\int e^{-\mathrm{pos}(z)/2}h(\mathrm{pos}(z))\chi(\gamma_Q z)\,d\kappa(z),
\tag{7}
$$

其中 $a_\rho=\dim\rho^Q$。原式中 $\mathrm{tilde}(\varphi,t)$ 恰为 $\widehat h(t)$。T 端 `wave:positive` 对应的左端是 $\int\widehat h(t)\,dN^T_\rho(t)$，右端的极点项相同。其余两项带负号，分别是对 $h$ 积分的

$$
d_\rho v_\rho(y)\omega(y)\,dy,\qquad
\sum_{p,j\ge1}(\log p)p^{-j/2} b_\rho(p,j)\,\delta_{j\log p},
\qquad \omega(y)=\frac{e^{-y/2}}{1-e^{-2y}} .
$$

这里 $p$ 只遍历素数，$d_\rho=\dim\rho$，$|v_\rho|\le1$，$|b_\rho|\le d_\rho$。G 的 `Full` 与 `primeMeasure` 给出相同的标量边际，故 G 端非原子余项的全变差由 $d_\rho\omega(y)\,dy$ 控制。第 1 节的类质量公式与 T 的 `wave:finite` 或 `thm:points` 加总平均公式给两端相同的素数幂项。

其实余有限相同已足够，这给出不依赖重建的交叉核对。`Setting.large` 作用于 $\gamma_Q$ 对应的开正规子群，T 端用有限 Galois 的算术标记。在所有足够大的素数处，对每个 $j>0$ 两端都是算术 Frobenius 的 $j$ 次幂的迹。对剩余有限个 $p$，令 $h_s(y)=h(y-s)$，$s\ge0$。在随 $s$ 平移的固定长度支撑内，每个 $p$ 只有有界多个 $j$，每项权重为 $O_h(e^{-s/2})$。两边连续余项亦有这个界。于是令 $a_t=m_G(\chi,-t)-N^T_\rho\lbrace t\rbrace $，有

$$
\left|\sum_t a_t\widehat h(t)e^{its}\right|\le C_h e^{-s/2}.
\tag{8}
$$

两种原子测度对 $(1+t^2)^{-1}$ 可积，$h$ 光滑紧支撑，所以级数绝对收敛。固定目标 $t_0$，可取支撑足够短的非负非零 $h$ 使 $\widehat h(t_0)\ne0$，因为相位在支撑上落在一个开半圆。取两谱支撑的并并加入 $t_0$，这是可数集。选 $\tau>0$ 避开所有 $(t-t_0)\tau\in 2\pi\mathbf Z$、$t\ne t_0$ 的共振。式 (8) 取 $s=k\tau$ 后乘 $e^{-it_0 k\tau}$。所得序列趋于零。对 $0\le k<n$ 取 Cesàro 平均，目标项保留，其他项按等比和趋于零，每个平均的模至多一。绝对可和性准许交换极限与级数，故 $a_{t_0}\widehat h(t_0)=0$。这就证明式 (5)。

`TailData` 把两条已平移公式的公共项、误差界和非共振检验列为输入。`match_waves`、`atomic_limit` 用控制收敛和 Cesàro 平均形式化抽取过程。频率指标取上述可数集。估计 (8) 的数论来源与测试步长的选取为本节文字证明。此路线没有假定任意 Artin 函数的零点先验在临界线上，也不要求两群所有不可约表示已经匹配。

### 6.2 从谱到度数

将 G 的有限层函数拉回 $Z_G$。在紧核上平均后，任何不经 $Q$ 分解的不可约酉表示都没有该核的不变向量，因不变子空间在正规性下为整个群的子表示。这里紧核指 $Z_G\to P_Q$ 的核，G 谱中的表示本来就对实截面平凡。用该核 Haar 平均，变换矩阵因此为零。其余表示恰好来自 $Q$。

G 的 `URep.hat` 用 $\rho(g)$，T 的 $A_\rho$ 用 $\rho(g)^{-1}$。对 G 的求和改用对偶 $\rho^\vee$，变换矩阵是 T 端矩阵的转置，Hilbert–Schmidt 范数平方不变。由 `Spectrum.conj`，

$$
m_G(\overline\chi,t)=m_G(\chi,-t)=N^T_\rho\lbrace t\rbrace .
$$

于是两侧两倍能量的级数逐项相同，均为

$$
\sum_{\rho\in\widehat Q}\sum_t N^T_\rho\lbrace t\rbrace
\left\|\int_{P_Q} A(x,g)e^{x/2}e^{itx}\rho(g)^{-1}\,dx\,dg\right\|_{\mathrm{HS}}^2 .
\tag{9}
$$

G 用 `normSq_eq_sum`、`Spectrum.Gives.hasSum` 及逆向 `fin`，T 用 `thm:energy`。两边正则性因此同时成立或同时失败。有限时，G 的 `square_fin_iff_subbundle` 给丛条件，`ht_K_eq_energy` 及 T 的 `energy:formula` 共同给出 $(w-\mu(A))\nu(A)+\frac12(9)$，这里最后一项表示式 (9) 的一半。`regular_and_cost` 用 `HasSum` 检查这个双向推论，`norm_transpose` 检查转置。无额外维数因子。若 $Q$ 平凡，G 的 `hasSum_plain` 与 T 的 `level:scalar` 也直接给出同一个 ζ 零点公式。

### 6.3 逐次修改、交数与接触测度

取非负紧支撑、各有限标签上光滑的 $H,X,B$，使 $w>\mu(H+X+B)$。光滑性保证式 (9) 有限。对一次增量 $X$，区间 $K_w(H+X)\le K_w(H)$ 的秩差为 $\mu(X)$，度数差为 $h_w(H+X)-h_w(H)$。T 端这就是 `D_{X;H}` 的数值。G 端用相应饱和代表的区间。若 $X,B$ 的闭支撑不交，定义

$$
J_w(H;X,B)=h_w(H+B)+h_w(H+X)-h_w(H+B+X)-h_w(H).
$$

式 (6) 已给两端相等。代入度数公式，质量项化为 $\mu(X)\nu(B)+\nu(X)\mu(B)$，剩下四项为能量的同一个差分，见  `prior_cancels` 和 `modification_pairing`。它正是 G 的 `Energy.len`。`Energy.Crosses.len` 给出积分，T 端 `points:separated` 给出同一形式并识别为限制映射的挠余核度数。在 $P_Q$ 上写作

$$
J_w(H;X,B)=\int\int R(x)X(x)B(xz)\,d\kappa_Q(x)\,d\Lambda_Q(z)
$$

其中内层 $\kappa_Q$ 是 $dx\,dg$，外层 $\Lambda_Q$ 在 G 端是总交叉测度投影后限制到单位元以外，在 T 端是 $R^{1/2}\Omega_Q$。G 端换序可用非负性，且相关函数的支撑紧并避开单位。由积分可知它不依赖 $H,w$。

进一步，两种外层 Radon 测度在 $P_Q\setminus\lbrace 1\rbrace $ 相等。固定支撑避开单位的非负光滑 $B$，令 $X$ 是收缩到单位的光滑非负函数列，规范化 $\int RX=1$，宽度可随测试增大。支撑最终分离，内层函数在同一避开单位的紧集上均匀收敛到 $B(z)$。取极限后得到两侧对所有此类 $B$ 的积分相同，按有限标签分别用光滑逼近即得测度相同。因投影的原像在实时间有界时紧，限制后仍为 Radon 测度。此结论也检测时间零但有限标签非单位的部分。单位元自身的质量不在检验内。

第 5、6 节在有限商的细化下相容。群同态拉回保持移位、反转与最大值，Haar 推前保持 $\mu,\nu$。对更细有限群，新增且不降到原商的不可约表示仍由核平均消去，降下来的表示有同一矩阵与谱。交数的四项因而逐项不变。以上没有构造对应的挠余核同构或一般交理论同构。

### 6.4 从有限层到整个时间与 Galois 商

将两边的总接触测度投影到 $P$ 后限制至 $P\setminus\lbrace 1\rbrace $。若一连续紧支撑函数的支撑避开单位，可选一个有限层使其支撑像仍避开单位。这是点与紧集分离，时间远离零的部分无需群坐标。再沿趋于单位的开正规子群作右平均，即得一致收敛的有限层函数。它们的支撑都包含在同一避开单位的紧集里，且可先在时间方向光滑逼近。因此两边在整个 $P\setminus\lbrace 1\rbrace $ 上相等。此处“投影后限制”至关重要，不能把投到单位的未知质量加入结论。

## 7. 目前能判定的边界

| 层次 | 已有结论 | 仍缺的结构 |
|---|---|---|
| 运动 | 共同时间与 Galois 商上的标记等变同胚以及正向返回 | 原运动群中不可见核的对应，以及整个相空间的比较 |
| 覆盖 | 全部数域标记覆盖的箭头、惯性和分歧指数，惯性轨道函子的所有自然映射 | 独立标记的稳定性，任意几何覆盖的分类，未经投影的自同构 |
| 全局及局部群 | 有限像、局部 Galois 商，一项有附加公理的全局提升 | 全部数域上的标记翻译和逐组联合共轭 |
| 丛 | 独立代表上的数值张量律，原始全域乘积和原始度数的障碍 | 可移动代表的下降、扭曲、精确结构、Hom 和张量相干性 |
| 几何 | 截面核族、有限谱、核度数、消失条件修改及分离交数 | 函子性截面对象、上同调比较、一般修改、对角及局部交理论 |

即使底空间和一切可见标签都给定，也不能单靠投影恢复原作用群胚。令 $P$ 正则作用于自身，再让 $P\times K$ 经第一投影作用于同一空间，其中 $K$ 是非平凡紧群。所有可见箭头一致，第一种作用的点自同构平凡，第二种为 $K$。群胚等价必须保持每个对象的自同构群。`invisible_factor` 和 `hidden_isotropy` 形式化此例的可见标签和自同构集。这个例子只针对遗忘核的操作。

**差异最早在哪里。** 若要求从投影数据恢复原始运动群，第一阶段已有信息丢失的反例。若限定于本文共同商，第一阶段及第二阶段重建标记的比较是正面的。第二阶段另加指定代数点时，式 (3) 给出检验本身的精确歧义。定理 A′ 表明若两点确有不同，则不能靠重选自然比较使两个投影同时吻合。若直接要求用原始高斯全域乘法和全部 T 丛作比较，第四阶段有严格的数值反证。上述三条的量词不同。迄今没有确定两套完整理论在允许所有适当模型、代表移动和其他比较映射之后必然发生严格差异的最早阶段。

进一步推进最有判别力的目标是证明 `Zones.Selects` 与首次返回的稳定性，构造全局数据的跨原文翻译，或找出允许移动和扭曲后仍保持的范畴不变量。本文证明了若干受限输入的不足，没有给完整原公理系建立逻辑独立性结果。

## 后续机器证明 · 定理 G

[Gaussian 源码证明](SourceBridge.zh.md)已经在原库的 `Matches` 条件下完成逐素数的返回重建，并给出任意闭子群上的剩余同余提升判据及点处惯性群的完整自然变换分类。旧文中的独立工程仍可原样验证。张量曲线的输入和完整几何比较范围不变。

## 全局共轭与标记障碍

[投影刚性定理](Rigidity.zh.md) 确定了同一条原库曲线的全部匹配投影，并给出独立标记变化能否同时校正的充要条件。它消去了假设中的逐处共轭与跨层相容条件。弱标记的反例只涉及 Tied，不涉及完整的两套原始几何。

## 有限扩域和全局投影的加强

[覆盖比较 C1–C4](CoverComparison.zh.md) 直接处理 Gaussian 原库任意 Base 的全部有限扩域及域嵌入、算术区间内的无穷扩域、同一返回元的跨层作用和连通分支。这里证明了核等式，还没有构造两套全局朗兰兹群的同构。

## 分歧处概率比较的加强

[测度比较 M1–M4](Measured.zh.md) 给出正次数的整体分布、给定重建标记的精确条件律、原始单行概率的定量界及独立标记的除子判据。不需排除小素数。

## 几何点和实际覆盖塔

[几何点比较 G1–G4](GeometricPoints.zh.md) 从 Gaussian 原始表示和余有限检验出发，确定所有周期点的算术投影、正次数返回、无穷位两种标签、分支以及实际层族的逆极限。该结果加强了局部与覆盖部分。它仍未解决独立给定的原始标记是否与这些点相同。

## 完整局部公式与原始行

[分歧与求值比较 R1–R4](Ramification.zh.md) 补上几何完备化的时间零、负时间、无穷处和相容塔上的唯一性。对每个原库 Base，原始交叉行几乎处处具有唯一的几何求值点，且其完整稳定子相等。独立 Zones 和归一化单行测度的进一步识别仍待证明。

## 特征标和向量丛数值层

[特征标与域变换](Characters.zh.md) 给出两个明确接口上的正特征标同构。[标量图高度](ScalarHeights.zh.md) 证明固定原始线性空间中标量零代价匹配的充要条件，或者给出对全部 Galois 代表和矩阵实现统一的线性偏差。哪个分支适用于原始两套理论，仍须核对相应输入。

## 闭扩张与有理层的提升

[闭扩张和无穷处方向](ClosedExtensions.zh.md) 给出固定 Gaussian 平移基底时的比较，以及对首次返回和环境态射的独立审计。[跨全体数域的同一个群映射](GlobalLabels.zh.md) 在原始中心同源和列明的分离与自守前提下给出拓扑群同构。这两项均未指出两个不同来源的底层平移基底相同。

## 两个可证伪的精确条件

[独立标记条件](IndependentTests.zh.md) 将全素数首次返回问题约化为逐标量逼近及有理框架的存在性。[固定 Weil 群条件](FixedWeil.zh.md) 将有理层同构的校正问题约化为共尾塔上连续秩一特征的余有限相等。它们分别量化了辅助系统和比较映射的自由。尚无由此得出的两套原始几何之间的绝对障碍。
