# 投影刚性与独立标记

使用 [定理 G](SourceBridge.zh.md) 的记号。$\Gamma$ 是 $\mathbf Q$ 的绝对 Galois 群。除保留的几何背景外，每个命题都注明需要哪种算术输入。

## R1 · 固定域数据决定唯一的整体共轭

**定理。** 设 $G$ 为任意群，$\pi,\rho:G\to\Gamma$ 为群同态，$\pi$ 满。对每个 $z\in G$，设存在 $d_z,e_z\in\Gamma$ 满足

$$
d_z\operatorname{Fix}(\pi z)\subseteq\operatorname{Fix}(\rho z),\qquad
e_z\operatorname{Fix}(\rho z)\subseteq\operatorname{Fix}(\pi z).
$$

这里固定域取在 $\overline{\mathbf Q}$ 内，允许两个包含映射互不相关。则存在唯一 $a\in\Gamma$，使 $\rho(z)a=a\pi(z)$ 对全部 $z$ 同时成立。不要求 $G$ 有拓扑，也不预设 $\rho$ 满。这是 [conjugator_of_fixed](Gaussian/Projection.lean) 的陈述。对一般有限目标群不能照搬下述证明，关键在于可以超出待测商构造新的代数数。

### 两个相互独立的检测元

固定连续有限观测 $t:\Gamma\to Q$。取非零代数整数 $\alpha$，使其稳定子正规并包含于 $\ker t$。可取一个有限 Galois 层的本原元，再乘整数清分母。[Generator.lean](Gaussian/Generator.lean) 还给出一个非零整数 $M$，可使所有非零共轭差整除 $M$。把 $M$ 乘以 $2$ 及需要避开的素数。考虑

$$
P(X)=\prod_{\beta\in\Gamma\alpha}(1+MX\beta).
$$

在每个整数处，它的值是被 $\Gamma$ 固定的代数整数。若整数值均为单位，则 $P^2=1$，和 $P$ 在 $-1/(M\alpha)$ 有根矛盾。故某个值有素因子 $p$。在 $p$ 上取适当延拓 $v$，使 $d=1+Mk\alpha$ 在 $v$ 处剩余为零。此时 $p\nmid M$，而且 $g d$ 在 $v$ 处剩余为零就迫使 $g\alpha=\alpha$。特别地，$v$ 处的 Frobenius 提升 $x$ 固定 $\alpha$，正规性使它固定所有共轭。再避开 $p$ 重做一次，得到 $q\ne p$ 及 $w,y$。两个素数均为奇数。见 [Schur.lean](Gaussian/Schur.lean) 和 [Split.lean](Gaussian/Split.lean)。



取 $r>0$ 使所有 $r$ 次幂都固定 $\alpha$，写 $m=p^r-1$。取 $D$ 为模 $p$ 非零非平方数，令

$$
b^2=1+(D-1)q^m(1-d^m).
$$

在 $v$ 处，右侧剩余为 $D$，因此 $x b\ne b$。若 $g\alpha\ne\alpha$，则 $g d$ 的剩余非零，其 $m$ 次幂剩余为一。故 $(g b)^2$ 的剩余为一。$x$ 固定这个平方，且 $g b$ 的剩余在 $\mathbf F_p$ 中。由于两个根模 $p$ 仍不同，$x$ 固定 $g b$。同理，在 $w$ 处因子 $q^m$ 消失，$y$ 固定 $b$ 的所有共轭。交换两素数得到 $c$。因而

* $x$ 移动 $b$，且 $x$ 移动 $g b$ 蕴含 $t(g)=1$。它固定每个 $g c$。
* $y$ 移动 $c$，且 $y$ 移动 $g c$ 蕴含 $t(g)=1$。它固定每个 $g b$。

构造见 [Quadratic.lean](Gaussian/Quadratic.lean) 和 [two_tests](Gaussian/Pair.lean)。这里用奇素数是为了构造有限观测的辅助检测元，并未从最终比较中排除 $2$。

### 用一个乘积强制整体相容

在 $G$ 中取 $r_0,s_0$ 满足 $\pi(r_0)=x,\ \pi(s_0)=y$。由反向包含可分别选 $k,l\in\Gamma$ 使 $\rho(r_0)$ 移动 $kb$，$\rho(s_0)$ 移动 $lc$。由正向包含，$\rho(r_0)$ 固定全部 $gc$，$\rho(s_0)$ 固定全部 $gb$。任取 $u\in G$，考虑

$$
z=r_0 u s_0 u^{-1}.
$$

则 $\rho(z)$ 同时移动 $kb$ 和 $\rho(u)lc$。即使左因子与右因子不交换，这点也成立，因为在相应测试位置，一个因子固定该元素，另一个移动它，且两者都是双射。固定这个 $z$，用**同一个** $d_z$ 的正向包含，知 $\pi(z)$ 移动 $d_z^{-1}kb$ 与 $d_z^{-1}\rho(u)lc$。应用两组检测元可得

$$
t(d_z^{-1}k)=1,\qquad
t(\pi(u)^{-1}d_z^{-1}\rho(u)l)=1.
$$

故 $t(\rho(u)l)=t(k\pi(u))$。取 $u=1$ 得 $t(l)=t(k)$。于是 $k$ 在该层对所有 $u$ 同时适用。所有满足这一要求的候选元构成闭集。任意有限组观测可以合并为直积观测，因此这些闭集有有限交性质。紧性给出全体观测共用的 $a$。

若 $a'$ 也可用，$a^{-1}a'$ 与每个 $\pi(z)$ 交换。特别与 $x$ 交换，故 $x$ 移动 $a^{-1}a'b$，于是 $t(a^{-1}a')=1$。任意两不同的绝对 Galois 元均可由有限观测分开，故 $a=a'$。详见 [Simultaneous.lean](Gaussian/Simultaneous.lean)。


## R2 · 同一曲线的所有投影与标记

**定理。** 令 $c$ 是具有原库所需结构的 Gaussian 曲线。若 $\gamma$ 满足原文的匹配条件，则任一连续同态 $\delta:Z\to\Gamma$ 有

$$
\operatorname{Matches}(\delta,c)\quad\Longleftrightarrow\quad
\exists!\,a\in\Gamma,\quad \forall z\in Z,\quad \delta(z)a=a\gamma(z).
$$

对这个 $a$，每个素数 $p$ 上按曲线的权测度几乎处处，两个重建处所满足 $v_\delta(x)=a v_\gamma(x)$。[projection_iff 与 projection_and_places](Gaussian/Projection.lean) 选取 $a$ 在素数、点、时间和有限层的量词之前。这里 $v_\gamma$ 代表定理 G 的唯一存在结论，未预设任何额外的独立标记。

### 从过截面数据到固定域

先证明一个决定特征标的引理。给定原库的导子背景，设两个酉表示的特征标在充分大素数 $p$ 的每个正整数次 $j$ 上，关于相应截面测度几乎处处相等。由原库的不可约分解和完成函数，将各个系数的积分相等代入 [极点阶数引理](Gaussian/Pole.lean)，得到零时间紧群上的 Haar 平均相等。有限个例外素数在此允许，固定大素数后的各次幂必须一起控制。将两边同时张量乘任一共轭表示，再分别用原来的两个表示作测试，相减就得到特征标之差的模方 Haar 积分为零。连续性及 Haar 满支撑给出逐点相等。用原库表示在时间方向的归一化带回全流。见 [Density.lean](Gaussian/Density.lean)。

让两个匹配投影使用同一条曲线的交叉测度。任一有限 Galois 观测只在有限个有理素数处分歧。由原库的逐次幂几乎处处共轭定理，任一有限商的特征标沿两个投影拉回以后满足上述引理。特别地，取任意开子群 $U$ 的陪集置换表示，若 $\gamma(z)\in U$，则其不动点计数非零，所以存在 $d$ 使 $d^{-1}\delta(z)d\in U$。让 $U$ 为 $\gamma(z)$ 固定的任意有限个代数数的共同稳定子。对这些闭条件取紧交，就有一个 $d_z$ 搬运整个固定域。对调投影得到另一个方向。见 [Character.lean](Gaussian/Character.lean)。由定理 G 证明中已独立得到的满射性及 R1，整体共轭存在且唯一。反向只需有限 Galois 层对应的子群正规，匹配条件随共轭保持。最后，首次返回的两个提升作用于相应处所，非平凡 Frobenius 不能固定两个不同的绝对有限处所，故标记也由同一个 $a$ 校正。

### 指定同一组弱标记时投影相等

若 $\gamma,\delta$ 都满足原库同一个 $A,c$ 上的弱条件 Tied，则 $\gamma=\delta$。这一结论见 [tied_unique](Gaussian/Base.lean)，不使用独立标记的精确稳定性。记 $J_p$ 为 $p$ 上全体点处惯性生成的闭正规子群。固定有限观测 $t$，充分大的 $p$ 有 $J_p\subseteq\ker t$。在同一个带标记点，取一个共同的首次返回 $z$。弱条件给出对该处所每个 Frobenius 提升 $f$ 均有

$$
t(f)=t(\gamma z)=t(\delta z).
$$

所以 $t(a)$ 与 $t(f)$ 交换。对同一素数上所有提升均成立这个断言，在处所的变量中是局部常值的。标记分布是 Haar 轨道测度，故从几乎处处可推到每个处所。其严格推导见 [Calibration.lean](Gaussian/Calibration.lean)。

最后，包含所有充分大素数处 Frobenius 提升的开子群 $V$ 必为全群。否则在 $\Gamma/V$ 上测试一切陪集的置换特征标。因其正规核也包含这些提升，应用上述特征标引理与平凡表示比较，得到该特征标恒等于指数。另一方面其 Haar 平均至多一，矛盾。见 [Generation.lean](Gaussian/Generation.lean)。取 $V$ 为 $t(a)$ 的中心化子的原像，得到在该层两个投影相同。令有限观测变化便得原断言。

## R3 · 哪些独立标记能被同时实现

**定理。** 固定素数集合 $P$，可为无限集。设参考投影 $\gamma$ 满足匹配条件，且在 $P$ 上有素除子密度相等及独立标记的首次返回稳定性。对每个素数选一个 $a_p\in\Gamma$，把该处所有标记重标为 $v\mapsto a_p v$。则存在一个匹配投影 $\delta$ 使改后的标记在整个 $P$ 上稳定，当且仅当存在 $b\in\Gamma$ 使 $a_p=b$ 对所有 $p\in P$ 成立。见 [simultaneous_marks](Gaussian/Profiles.lean)。它量化了所有满足匹配条件的投影，并允许把整个 $P$ 同时纳入检验。

重标直接在原库的 Zones 上构造。把测试函数与按素数选定的作用复合，利用其开稳定子的正规核仍开，保持简单性。每个素数上的积分由 Haar 平移不变性保持。复合保持线性和下确界，并且有理素除子原封不动。选择的处所随之几乎处处变为 $a_p v$。见 [Relabel.lean](Gaussian/Relabel.lean)。

若 $\delta$ 实现了重标，R2 给出共同共轭元 $b$，使 $a_p^{-1}b$ 固定几乎所有原标记。对每个代数数，把绝对值不变这个局部常值的测试从几乎处处推到所有处所，得到 $a_p^{-1}b$ 固定 $p$ 上的每个绝对处所。每个素数上至少有两个不同处所。事实上取 $x(1-x)=p$，有理数中无根，故有自同构交换两根。若这个交换固定给定处所，两根的绝对值相同，由乘积知均小于一，与其和为一矛盾。于是固定所有处所的元只能是单位元。反向用 $b$ 共轭 $\gamma$ 即可。这个论证包括 $2$ 和 $3$。

### 原库弱条件的不充分性

给定任何一个满足 Tied 的 $(A,c,\gamma)$ 和指定 $p\ge 5$，都存在同一条曲线、同一投影和同样有理素除子的一组 Zones，使 Tied 仍成立，却没有任何对新标记满足 Tied 的投影能在这个 $p$ 处稳定。甚至没有任何匹配投影能在所有 $q\ge 5$ 同时实现这些标记。见 [weak_insufficient](Gaussian/Ambiguity.lean)。

如果原标记已经失败，直接使用它。否则只在 $p$ 处取一个非平凡点处惯性元作为 $a_p$。它在 $J_p$ 中，所以弱同余关系保持。若原投影也能实现新标记，则按上面的满支撑论证 $a_p=1$，矛盾。其他满足 Tied 的投影由 R2 的唯一性排除。能使所有 $q\ge 5$ 精确稳定的匹配投影自动满足新 Tied，故最后一种可能也被排除。

### 反向核查与边界

* R1 中乘积对应的搬运元必须同时适用于两个代数数。先取所有有限子集的共同稳定子再取紧交，避免把逐个元素的选择混用。乘积的顺序也在 [Lean 证明](Gaussian/Simultaneous.lean)中固定。
* R2 的两个投影先放在同一条曲线上。它没有假定两个独立的几何模型已由某个同构识别。共轭的是到绝对 Galois 群的投影，尚不能由此恢复整个连通核及局部嵌入。
* R3 的反例适用于真实的 Tied 和 Zones 类型。原库的 [Base](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/BaseHypothesis.lean#L21-L41) 还要求同一组 Zones 带有超矩阵结构。重标一般能否搬运它，以上论证没有给出。尤其没有推出两套原始几何不等价。
* [ExactBase](Gaussian/Base.lean) 明确写出构造性见证还须满足的两个条件。对于任意给定 Base，定理 G 已可重建与投影适配的处所。它是否等于该 Base 预先给定的标记，是另一个量词不同的问题。
