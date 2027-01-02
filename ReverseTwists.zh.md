# 独立张量扭曲的反向问题

[两条嵌套链](FiberSeparation.zh.md) 已经排除了从满足相对闭包条件的范畴到指定 Gaussian 对象范畴 $G$ 的等价，即使每一对对象的张量积都允许一次独立的可逆扭曲。怎样在反向排除同样的弱条件？反过来用准逆的困难在于，等价只给出可逆对象的原像，未必给出张量可逆性。以下证明同时适用于指定的一般纤维。

## 反向结论

设 $A,C,G,G_\eta$ 同 [上一节](FiberSeparation.zh.md) 定义。$G$ 是任一 gln 的 World 中指定的 Obj，$G_\eta$ 是它的秩零 Serre 商。保留上一节关于常值链和半秩对象的输入。在 $A$ 侧取 [System](Gaussian/UnitKernel.lean) 和 [Action](Gaussian/NeutralAction.lean) 的输入，在 $C$ 侧取 [GenericRank](Gaussian/GenericDivision.lean) 的输入。两侧各自用到的目标范畴有编织。一般纤维还使用从 $A$ 到 $C$ 的可加函子，在对象上保持二元张量积，且被消去的对象秩为零。精确的两个独立命题见 [reverse_twists 与 reverse_generic_twists](Gaussian/ReverseTwistObstruction.lean)。

两个方向 $G\to A$ 与 $G_\eta\to C$ 都不存在满足以下条件的范畴等价 $F$。

$$
 \forall X,Y\quad \exists I_{X,Y}\text{ 可逆},\quad
 F(X\otimes Y)\simeq (FX\otimes FY)\otimes I_{X,Y}.
$$

这里没有要求比较尊重单位、秩、度、标记、有限位对象、各同构的自然性或结合相容性。只对等价提出这一条件。没有排除任意遗忘张量的等价。原文到这些假设的对应和限度见 [范畴输入核对](CategorySeparation.zh.md) 及下文。

## 为什么目标单位的自同态环是除环

用 $r$ 表示目标的实值秩。在凝聚范畴中，单位的子对象是丛，因而其中秩零者为零对象，并且与此子对象张量保持单态、满态。这正是 System 的三条非数值输入。对单位的自同态 $f$，取核 $K$。利用左右单位相容性和核的泛性质，$f\otimes 1_K=0$。将 $f$ 的像分解与 $K$ 张量，仍为满态后接单态，所以 $\mathrm{im}(f)\otimes K=0$。秩的乘法表明像或核的秩为零。若 $f\ne0$，则核为零。此时单位到自身的单态必满，因为真单态不能同时保持秩与度。这就证明了 [division](Gaussian/UnitDivision.lean)。一般纤维中任意非零对象都有正秩、张量保持单态与满态，可将辅助度函数取为零。由可逆对象的张量自等价，除环结论同样适用于每个可逆对象。

## 大直和迫使扭曲匹配

抽象地写 $F:D\to B$。只要求 $D$ 的右张量在对象上分配有限直和。在 $G$ 上用编织和左张量可加性。在 $G_\eta$ 上由局部化的本质满性、可加性和张量同构推出分配律。

取 $H=F\mathbf1$。将目标单位写成某个对象的像，可见 $H$ 可逆。固定 $x,y$ 且 $Y=Fy$ 可逆。置 $U=H\otimes Y,\ X=F(x\otimes y),\ Z=Fx\otimes Y$。将比较条件用于 $(n\mathbf1\oplus x,y)$ 一对对象，得到某个可逆 $I$ 使

$$
 nY\oplus X \simeq n(U\otimes I)\oplus (Z\otimes I).
$$

$nY$ 表示 $n$ 份直和。此处同一个 $I$ 作用在右侧的两个直和项上，因为它们来自同一个乘积。$I$ 可以依赖 $n$。

若 $Y$ 与 $U\otimes I$ 不同构，则经过另一个对象再回到自己的任意复合均为零。否则两个除环条件会使二者同构。故 $nY$ 是 $Z\otimes I$ 的收缩项，$n(U\otimes I)$ 是 $X$ 的收缩项。选 $n$ 使 $nr(Y)>r(Z)$ 且 $nr(U)>r(X)$，这在知道 $I$ 之前即可做到。若 $r(I)\le1$，第一条不可能。若 $r(I)\ge1$，第二条不可能。证明见 [Amplification](Gaussian/Amplification.lean)、[CopyCapacity](Gaussian/CopyCapacity.lean) 和 [CalibrateUnits](Gaussian/CalibrateUnits.lean)。

由此重复项同构。[CancelDivision](Gaussian/CancelDivision.lean) 用分块消元逐个消去重复项。若左上角为零，先作可逆的初等行变换。无需有限长度或 Krull–Schmidt 性质。得到 $X\simeq Z\otimes I$，与 $Y\simeq U\otimes I$ 合并即得

$$ H\otimes F(x\otimes y)\simeq Fx\otimes Fy. $$

## 将任意可逆扭曲提回

对目标任意可逆 $V$，选 $y$ 使 $Fy\simeq H\otimes V$。上式给出对每个 $x$ 都有 $F(x\otimes y)\simeq Fx\otimes V$。再对 $V^{-1}$ 作一次，用充分忠实性可证 $y$ 可逆。故像之间的任意可逆扭曲都能提回，见 [ReflectTwists](Gaussian/ReflectTwists.lean)。[inverse](Gaussian/InverseTwists.lean) 将它用于准逆，再由正向两条链的障碍得到矛盾。

本结论仍局限于上述辅助范畴和秩零商。任意扩大码的实现、改用别的 Serre 商或取下降子范畴均须重新检查输入。

## 后续结果

在相对闭包提供所有正实秩的可逆对象时，[普通范畴比较](PlainCategories.zh.md) 已排除忘掉张量的等价，并且给出只比较丛的结果。本文较早的结论保留其较弱的对象存在假设。
