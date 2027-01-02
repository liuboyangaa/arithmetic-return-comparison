# 忘掉相对闭包的哪些对象会改变比较

[上一轮](PlainCategories.zh.md) 排除了指定整套范畴之间的普通等价。这里用同一判据反过来检查它对选取范畴的依赖。两个结果可以同时成立。

* gln 选用的相干范畴由一个自由 block 生成。
* ATC I 经过相对闭包的相干范畴和一般纤维范畴，分别都不能由任何可数列生成。但任意预先指定的两列对象，可以同时放进一对严格较小、可数生成的满子范畴中。这一对保留所有选中对象的子商、有限张量、有限直和、态射、核与余核。它们也保留了丛的覆盖性质、一般纤维的截面和子对象，以及原有一般纤维函子的限制。

这里“生成”始终表示要求包含单位、对二元张量、有限直和、子对象、商对象和同构封闭。没有另行要求任意扩张封闭、极限完备、相对闭包或存在所有中性可逆对象。[TensorGeneration](Gaussian/TensorGeneration.lean) 按此定义证明 `gaussian_generator`、`coherent_not_generated` 和 `generic_not_generated`。可数生成指生成对象能排成序列，子对象本身可以不可数。

## 一个 block 生成 Gaussian 的具体实现

取 $G=\operatorname{Obj}(L)$，$L$ 是任意固定 World。令 $F_s=(s,\bot,\top)$。在 gln 的 [实现码的证明](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/Code.lean#L77-L97) 中，流上各点的对象本来就是 $F_{\rm block}$ 的子对象。以下结论覆盖整个 $G$。

[FreeBlock](Gaussian/FreeBlock.lean) 对 [自由对象的原始定义](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CategoriesAndStructures/CategoryOfStructure/Monoidal.lean#L10-L14) 证明
$$
 F_{\mathrm{unit}}=1,\qquad F_{s\cdot t}=F_s\otimes F_t,\qquad
 F_{s+t}\hookrightarrow F_s\oplus F_t .
$$
积的等式逐纤维使用顶族的乘积计算。和只需单态。两投影同时消去一个箭头时，它的像中每个向量的两组坐标均为零，故该箭头为零。对形状作归纳，再用任意对象是对应 $F_s$ 的子商，即得生成。这里没有假设原始几何范畴能从点集唯一恢复，也不需要比较函子指定 block 的像。

## ATC 的两个满子范畴

设 $P:A\to C$ 是 ATC I 的一般纤维函子，采用相对闭包后的系统。给定两列任意对象 $S_n\in A$ 和 $Z_n\in C$。选丛 $V_n$ 满射到 $S_n$，另选丛 $W_n$ 使 $Z_n$ 是 $P W_n$ 的子商。后者来自 [trimmed 的定义](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2654-L2658)。把两列丛合并为一列 $U$。对任意序列 $V$ 写
$$
 \mathcal H(V)=\{X\mid X \text{ 是由 } 1,V_n \text{ 组成的某个有限直和与张量表达式的子商}\}.
$$
考虑一对满子范畴
$$
 A_0=\mathcal H(U),\qquad C_0=\mathcal H(PU).
$$

[PairedRestriction](Gaussian/PairedRestriction.lean) 的 `restriction` 同时给出包含性、保张量的对象封闭性、丛覆盖、可数表示和严格真包含。相关引理提供以下更详细的保证。

1. [CountableHull](Gaussian/CountableHull.lean) 和 [HullUniversal](Gaussian/HullUniversal.lean) 证明子对象、商对象和有限直和封闭，从而是阿贝尔满子范畴，包含函子保有限极限和余极限。表达式可数，子商在小范畴中仍有原来的单满表示。`minimal` 说明任何含选定生成列、满足上述封闭条件的满子范畴必包含它。这里的最小性相对于所选的丛列 $U$，没有断言覆盖丛选法唯一。
2. [HullBundles](Gaussian/HullBundles.lean) 证明这些表达式是丛，丛对子对象封闭，且每个小范畴对象仍有来自内部丛的满射。`same_bundles` 证明在内部检测无扭性与在原范畴中相同。若 $X,Y$ 分别是两个表达式的子商，将其中的两个子对象张量，相应的包含仍单，因为这一步张量的因子都是丛。将两个商映射张量仍满，此处只需一般张量右正合。[HullTensor](Gaussian/HullTensor.lean) 由此证明张量封闭。
3. [AllSubobjects](Gaussian/AllSubobjects.lean) 给出小范畴和原范畴的子对象偏序之间的序同构。它沿包含函子送出每个单态。反向用子对象封闭性提升单态，满忠实性提升并反映因子分解。[HullCuts](Gaussian/HullCuts.lean) 也给出了态射和从单位出发的截面的显式双射。由于使用满子范畴，态射就是原来的态射，复合及既有运算沿用原定义。这里没有宣称重建所有上同调。
4. [HullRestriction](Gaussian/HullRestriction.lean) 将 $P$ 限制成正合函子 $A_0\to C_0$。它与原包含函子构成交换图。对每个有限表达式，使用 $P$ 的二元张量同构和直和同构，得到对应的表达式。因此每个 $C_0$ 的对象仍是某个 $A_0$ 中丛的一般纤维的子商。
5. [ProperHull](Gaussian/ProperHull.lean) 证明存在可逆 $X\in A$ 同时满足 $X\notin A_0$ 及 $PX\notin C_0$。因为 $C_0$ 有可数表示，包含函子保单满，它在 $C$ 中至多涉及可数个可逆简单对象的秩。相对闭包提供遗漏的正秩。故仅靠这组有限运算，任何可数个给定对象都不能生成整套范畴。

## 对原始数据的含义

这次保留了任意大的子对象族。例如选一个 $X$，即同时保留所有映入 $\operatorname{Sub}(X)$ 的标记取值。对可数个位的实位移线，给定 [位移的单调包含](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2682-L2688)，只要在列表中放入每一位所有自然数上界的线，就自动包含这一位的全部实参数位移。任意两个这样的线之间的既有态射和余核也保留。[HullLists](Gaussian/HullLists.lean) 形式化了两列对象的选取和自然数上界论证。这里没有要求相对闭包中任意不可数族的算术生成数据都能放进同一对小范畴。

ATC I 在 [第一个相关定义](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2633-L2658) 引用 [H 的第 5.1 节](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L31212-L31225)。H 的相干范畴采用双可加右正合张量，丛的张量仍为丛，固定丛时张量正合，一般纤维范畴采用双正合张量。对称性允许换边使用。由此逐项得到 `FlatRules`，以及正合保秩的一般纤维函子。`coherent_rules` 从这些条件推导所用的秩正性和可加性。ATC I 的 [相对闭包命题](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L10772-L10786) 同时给出 trimmed 条件和每个正实秩的可逆对象。H 的固定版本源码共 3,948,705 字节，SHA-256 为 `54f32184eb39b15c5a567d847c6425fc6e8799ba484889baf247d7a4fd237830`。

**反向审查。** 这一对小范畴仍有可数表示。因此，整套范畴上的可数性障碍确实会因缩小而失去区分力，哪怕指定对象的全部子商、丛、一般纤维和截面数据都保留在内。这没有给出两个小模型的等价，也没有证明小范畴本身满足相对闭包或整套算术系统的其他存在条件。证明中没有假设张量对任意对象左正合，没有从每个对象有一个覆盖推出所有覆盖可统一选择成相容的等价函子。

若要排除小模型间的比较，下一步需检验给定生成丛的张量词之间的全体态射、子对象及其复合是否可由同一组数据恢复。若要把整套范畴的差异提升为裸几何的差异，则需证明底层几何强制恢复整个闭包。上面的限制定理指出，仅说明几何决定可数个对象及其所有有限张量与子商，尚不足以完成后一条路线。
