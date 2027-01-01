# 研究续记与依赖图

## 第一轮 · 独立标记与两处分离

这里补充[原比较论文](Comparison.zh.md)。旧证明保留了没有给定精确标记时的路线。新增证明针对已经由另一构造选出延拓的情形，目标是辨认这个延拓，避免事后更换标记。

### 1. 绝对分解群的分离

设 $K$ 是代数闭域，代数于 $\mathbf Q$。设 $v,w$ 是 $K$ 上两个非平凡的实值绝对值，且不等价。若 $\sigma\in\mathrm{Aut}(K/\mathbf Q)$ 同时保持两个绝对值，则 $\sigma=1$。这里等价意味着对任意 $x,y$，两者给 $x,y$ 的大小比较完全相同。

分解群交集的结论是经典事实，可参看 [Ivanov 对 F. K. Schmidt 定理与限分歧情形的说明](https://math.ruhr-uni-bochum.de/fileadmin/content/Mathematik/Arbeitsbereiche/Gruppe_Ivanov/Loc_Corr_on_boundary.pdf#page=4)。下面的直接证明在 [Disjoint.lean](Disjoint.lean) 中完成。结论针对绝对群，不能据此断言有限商或限分歧商有同样性质。

**证明。** 取 $a$ 使 $v(a)>1>w(a)$。因为 $a$ 代数，正向迭代的集合 $A=\lbrace \sigma^n a:n\ge0\rbrace $ 有限，且 $\sigma$ 在 $A$ 上是置换。故 $b=\prod_{y\in A}y$ 满足 $\sigma b=b$，并保留两条严格不等式。令 $t_n=1/(1+b^n)$。在 $v$ 下它趋于零，在 $w$ 下它趋于一。分母从不为零，因为 $n>0$ 时 $v(b^n)>1$，而 $n=0$ 时分母为 $2$。

对 $x\in K$，令 $P$ 为其次数 $d$ 的首一最小多项式，令

$$
Q(X)=\prod_{i=0}^{d-1}(X-i),\qquad R_n=P+t_n(Q-P).
$$

首项消去保证每个 $R_n$ 恰有次数 $d$ 且首一，所有系数都被 $\sigma$ 固定。若首一多项式 $R$ 次数为 $d$ 且 $u(R(y))<r^d$，则至少有一个根 $z$ 满足 $u(y-z)<r$。这是按重数分解后的乘积不等式。

选正数 $r$ 使 $w$ 下各整数中心 $0,\ldots,d-1$ 的开球互不相交。由 $R_n(i)=(1-t_n)P(i)$，充分大的 $n$ 使每个球至少含有一个根。不同根总数至多 $d$，所以每个球恰含有一个根，所有根都已列出。自同构保持这些球，因此逐个固定所有根。这里没有假定根在形变中能连续编号。

在 $v$ 下，$R_n(x)=t_n Q(x)$ 趋于零。若 $\sigma x\ne x$，取 $\epsilon=v(\sigma x-x)/2$。对同一个充分大的 $n$，有根 $z$ 满足 $v(x-z)<\epsilon$ 且 $\sigma z=z$，于是

$$
v(\sigma x-x)\le v(\sigma x-z)+v(z-x)=2v(x-z)<2\epsilon,
$$

矛盾。若两绝对值等价且在某个非零 $a$ 上有共同的非一取值，则等价的幂指数必须为一，故两者相等。这解释了标准化在唯一性中的作用。$\square$

**依赖。** 有限轨道给出固定分离元，随后由逼近参数、乘积估计、不交球和次数上界推出刚性。主声明为 `TwoPlaces.disjoint` 和 `TwoPlaces.normalized`。该结论包括非平凡惯性元。单位元仍固定全部处所。它不直接解决旧证明中不同正次数元素是否属于同一处所的问题。

### 2. 给定标记后的稀疏测试

令 $G$ 为紧拓扑群，连续有限观测分离点。$D,S\le\mathbf Z\times G$ 分别为要恢复的返回群和事先选定的局部群。记 $D_j,S_j$ 为相应的片，$I=S_0$，$H=D_0$。设每个 $D_j$ 紧，且 $\varnothing\ne D_1\subseteq S_1$。针对参考群 $S$ 使用下列两个可独立检查的局部条件。

* 对每个正整数 $j$ 和每个有限观测 $q:G\to Q$，有开纤维的交换群特征，在 $S_j$ 上为常值 $b$。若 $b^n=1$ 则 $Q$ 中所有元素的 $n$ 次幂为一。
* 若 $j>0$ 且 $x,axa^{-1}\in S_j$，则对任意 $f\in S_1$ 和每个 $q$，存在 $n\in\mathbf Z,u\in I$ 使 $q(a)=q(f^nu)$。

在这些前提下，$D=S$ 等价于下面的一条性质。对每个 $q$，存在一个正整数 $j$ 被 $|Q|$ 整除，使得对所有开子群 $U\le G$，

$$
 S_j\cap\bigcup_{a\in G}aUa^{-1}\ne\varnothing
 \quad\Longrightarrow\quad
 D_j\cap\bigcup_{a\in G}aUa^{-1}\ne\varnothing .
$$

每个 $q$ 可选不同的 $j$，但同一个 $j$ 要对所有 $U$ 有效。只测正规子群不在证明的覆盖范围内。

**证明。** 取 $f\in D_1$。因 $D_0=f^{-1}D_1$，立得 $D\le S$。固定 $q,j$，任取 $s\in S_j$。对另一个任意有限观测 $\ell$，将 $\ell$ 与对应于 $(\ell,j)$ 的特征合并。取 $U$ 为 $s$ 的联合像生成的循环群的逆像。测试给出 $D_j$ 中的元素，其某个共轭在联合像中等于 $s^n$ 的像。比较特征得 $b^{n-1}=1$，因此在 $\ell$ 下这个共轭已经等于 $s$ 的像。共轭并紧，且不同观测可取乘积，故 $s$ 属于 $D_j$ 的共轭并。

对任意 $i\in I$ 应用于 $s=f^ji$。写 $s=aya^{-1}$，其中 $y\in D_j$。用局部条件将 $q(a^{-1})$ 写成 $q(f^nu)$。由 $q(f^j)=1$，

$$
q(u i u^{-1})=q(f^{-n}(f^{-j}y)f^n)\in q(H).
$$

每个 $q(I)$ 中的元素在 $q(I)$ 内共轭到 $q(H)$。真子群的共轭并不能覆盖有限群，故 $q(H)=q(I)$。对所有 $q$ 使用 $H$ 的紧性得 $I=H$，再用 $f$ 生成所有次数，得到 $D=S$。必要性取 $j=|Q|$ 即可。$\square$

[Anchored.lean](Anchored.lean) 以 `cofinal_full_level` 实现有限计数，以 `recover_selected` 得到整群相等，以 `selected_comparison` 给出唯一带基点的约化轨道同胚。原来的 [Covers.lean](Covers.lean) 与 [Rigidity.lean](Rigidity.lean) 在这一个绝对群上同时作用于所有覆盖。这个顺序避免逐层选择不能兼容的共轭元。

### 3. 反向核查与下一道关口

| 需要排除的错误 | 检查结果 |
|---|---|
| 用模全部惯性正规闭包的同余代替 $D_1\subseteq S_1$ | 同余不足，仍须另行验证首次返回 |
| 只在某个固定有限商中分离两个处所 | 证明用全部有限观测及紧性 |
| 从某个初次返回属于 $S_1$ 推出所有初次返回都属于它 | 此步不能成立，明确需要整片包含 |
| 从一个带基点的约化轨道同胚推出整个空间等价 | 尚缺测度纤维、覆盖的几何实现及高阶结构 |
| 从初次返回的唯一处所推出惯性群已满 | 正次数覆盖测试与有限群计数仍必需 |

原库的 [Base 存在性证明](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/BaseExistence/Main.lean#L12-L36) 在最后包装前保留了比公开的 [Tied 条件](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Model/BaseHypothesis.lean#L12-L17) 更强的中间数据。这给出一条证明某个共同构造满足首次返回条件的路线。即使这条路线通过，也不能把存在量词改成对每个 Base 成立。后续工作还需核对这个构造能否同时携带全局朗兰兹数据。

## 第二轮 · 直接使用 Gaussian 源码

[完整证明与核查](SourceBridge.zh.md)给出了第一批 37 条源码定理。改用绝对处所及逐点惯性谓词后，圆分特征、局部分解、Haar 推前、非正规域中分歧素理想的正性和从原库系数公式到单向测试已经接通。这里通过的是条件定理，仍须消去曲线的解析条件与支撑输入，并检验独立标记。
