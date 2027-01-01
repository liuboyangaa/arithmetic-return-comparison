# Verification record

The final snapshot was checked with Lean 4.34.1 on Windows. The published Lake manifest pins mathlib to [d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). Source dependencies were staged from archives of the pinned revisions. Precompiled mathlib objects were taken from the matching cache.

| Check | Result |
|---|---|
| Strict Lake build with warnings treated as errors | Pass, 15 proof modules and the audit module |
| Theorem audit | Pass, 148 out of 148 printed dependency reports |
| Allowed theorem dependencies | Only propext, Classical.choice and Quot.sound |
| Source scan | Pass, no proof placeholders, custom axioms, native decision shortcut or unsafe declaration in the Lean sources |
| Replay of the 16 project modules with leanchecker | Pass |
| Fresh kernel replay of Audit and its transitive imports | Pass |
| Separate build of the distribution in a new directory | Pass, including the full audit and ordinary module replay |

For the clean copy, Lake's local package override file selected the already staged dependencies. The published Lake configuration and manifest were used unchanged in that copy. No local package override is included here. Re-downloading the entire dependency graph on a second machine has not been tested.

To rerun after preparing the dependencies, use the following command.

~~~sh
python verify.py --fresh
~~~

The script also accepts a run without the final flag, which omits the additional replay from the empty kernel environment. These are in-kernel checks with Lean's toolchain. They do not provide a second implementation of the kernel.

## Scope of the audit

The 137 earlier theorem declarations are retained. Eight new theorems in [Disjoint.lean](Disjoint.lean) prove absolute two-place separation and its supporting arguments. Three in [Anchored.lean](Anchored.lean) implement the second reconstruction route. Both checks use identical Lean sources.

The audit proves the precise Lean statements, including all their explicit hypotheses. It does not itself establish the inputs for either entire source geometry. The [research log](ResearchLog.zh.md) explains the first-slice and local tests, along with the missing steps. The original [mathematical argument](Comparison.zh.md) and [source map](Sources.md) remain available.

## Source-level Gaussian checks

| Check | Result |
|---|---|
| Original gln source graph | 1236 files, pinned to [9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) |
| New source-specific modules | 32 proof modules plus their audit |
| Strict compilation and dependency reports | 172 of 172 pass, only the three standard dependencies above |
| Kernel replay | All bridge modules passed, plus a fresh replay of Gaussian.Audit and its full import graph |
| Separate build | Published Lean sources recompiled with the staged upstream objects, dependency audit and ordinary replay passed |

The [source verification script](verify_gaussian.py) is an additional check. It uses a full mathlib cache at the same revision. The gln sources were compiled locally from the pinned archive with the upstream options for the imported roots. The clean bridge build used the same compiled gln objects. The public script can either rebuild them or reuse them. The fresh replay used the working tree with identical Lean source text modulo line endings. It covers the imported declarations, including mathlib. This check does not certify the entire gln repository or the tensor-curve paper. Scope, mathematical inputs and dependencies are documented in the [source bridge](SourceBridge.zh.md).

## File digests

SHA-256 over the distribution bytes, excluding this record.

~~~text
180d42b1590f0b2744d6347e7c363a68ba1b7a5956adc28f8a830cd64f5821fe  Anchored.lean
26fc52e265fdbe3377441010cae52e02970a9c72a2c1e2c0634995b7fb777304  Arithmetic.lean
75905d5f60101d6d79e7e9ab395b1333340c4be12720967c5397c083985b1d8b  Audit.lean
da0476fcccdca3ec069f1586a3271415953dba94307e9af879b4c1057ab7d4a1  ClassMass.lean
f6126e924cc8af392ee6b8cc895aa2ee6461f55d09c693b0e1092207aa456872  Comparison.lean
9d79569e7ebeb9629455dee3a5d134255cc66fca8c255e04a13c0877ca40aa21  Comparison.zh.md
252c52084970c86600566fe8991855acc5655dbc4d54f0905629b91872a5fa58  Covers.lean
a212137b9baa980d2615f90e98367f21a021ad5e345fffafd2d953560af98a05  Disjoint.lean
f3f37db95a68958c963fba24e9624fcab6d802ddc6045647a141bbf18fd28827  Gaussian/Ambiguity.lean
c7bb0bc4cf0fa043374ed33c54c21e5694ca0517d3cd98589eefbd996f164c56  Gaussian/Audit.lean
557fd71329d18522588b75352c28e99214d7f99c5444e2ff42a21923927e212a  Gaussian/Base.lean
23945e8f13ebaa0e4f7a77a9b1b25637887f2da84daa892c7c6b20defc17f7cf  Gaussian/Calibration.lean
9a69f9216aded3eaacaf55a8034112ffccf642c9083dcfc6bffc58421b3534ed  Gaussian/Character.lean
f74f15ca0ea6feae5718f26c6fc7963dd12c0538cefa72085823d884b636ed03  Gaussian/Closed.lean
61247a48c3782e0221c373b16c003158e0eeb01f816844685e15ad7a7175c80d  Gaussian/Concentration.lean
7175fbc9bc5c468fa5a4ae6d5bdbc4378b1fd9ddd5cec956bdd90f6b54c8a865  Gaussian/Curve.lean
a6a4f9d59544e3de3dbc5b61425cc416522fe1905a4227b48c9bc489c76ac7e7  Gaussian/Cyclotomic.lean
b3c7433dd50026c5fe4bbe23e7d39ef8b6a2bb01216bed0c9faa3c1367e90d70  Gaussian/Density.lean
b2499f1d44981d3705ca6eb97a48f8207a2f4acbce9df24409894a2de4049f65  Gaussian/Generation.lean
17c5adc36a0d8f4fc5ef5ec941177db628470af5ed4512ea5866dda9c0f64221  Gaussian/Generator.lean
cf9af5652863f8551e0acc78a01a75c2145d1622b2c277ce7adc8ed6f3524906  Gaussian/Inertia.lean
98a139137a65697342aa1ec882ad6e27bb0193be103060917b3f91a423607f54  Gaussian/Local.lean
6e57e1da4d77718c3d59ecd254025a1ee3fba6ad3cdddedba311d4e32384d94c  Gaussian/Main.lean
9d952df19352f0bf8003e8cb2e56f04f8b94d585351e860ded7e1df4a58e2b50  Gaussian/Mixed.lean
733c226cf58021225948b8818d2d8d628750ac3e1cfc7f7d0dd89e4461a40ba7  Gaussian/Motion.lean
926b0f417326c43de2726ee76856d0422a9f3ce36977710bbe7505b806c0c606  Gaussian/Pair.lean
d5f662886621e46525956ad7f24f7a3d77d216b1af361ef0465c52fe949b53f8  Gaussian/Places.lean
4aa677f3cc382272a79e72797336ef47f67ea49ae9fecc684e661a7db4aa9aa2  Gaussian/Pole.lean
602e69eb540175e3b344979d3e267000aafd2f4970120f66d53a63b21ccb684b  Gaussian/Positive.lean
5bd3821ef1ec0311cbb3e734bdc12c373affaf4ede8951fe59b3c59b8efde90c  Gaussian/Profiles.lean
ec07ce90caa0fe403134ef9fc989f2c458dd8279cf17ecd75d70e213d0547fc6  Gaussian/Projection.lean
5829833fe310b709e8dca9343df18b936c846516082dbbeee913e7d5a62ea12d  Gaussian/Quadratic.lean
c25f4f5c2bfc70c1b1c5444eff83317c5ab2f2ab0ade107c2f8cd6e5895bc720  Gaussian/Reconstruction.lean
8a893a4e2731adb925f3fc0a49437bab8b2a91ac7e35eb4ba6a25cb285347816  Gaussian/Relabel.lean
eb0b71cb9c284b7bce95986aa3100189f8c4f820a0f355f11aa7a59901a8f384  Gaussian/Reverse.lean
28ca36c572ce35a328703efb7aee5b0a4c0f741372b9c596d5f642318212f938  Gaussian/Schur.lean
a791281ea686a57f96e26577cb95ee5d775d52a9aebe1ad3940865ae00c71425  Gaussian/Simultaneous.lean
2c73c4020b972cb8dad7837d55da1a48c173e8bcd156660a6bf12039c4599334  Gaussian/Split.lean
7c5664f9ed407007b0d09261cc334f9e2390820c0b6fab3c1f1ee4667e752e7c  Gaussian/Support.lean
cf98a58142a250c03816c3e2e6466299bbfb8f217a292205565d55f141a8330a  Gaussian/Transfer.lean
69789957e4e7c0244a735d1c199eeb88ea6d348501e82a61fb67d373d626ef22  Gaussian/Zones.lean
7ff94e2b5c422e8c69a8cdb01217ac394b969a2b912a60dd49504c646d8e0bab  GaussianSources.json
80f035bf6caeeb6f53a7b4190863c0125a5b5fed6ada0b9090d67a5a63c22755  Global.lean
aa4c4e618fb65c7cef73dfa73740f3eadc0ed6f0d75ed2379135c5e7d7724952  lake-manifest.json
85eda9bfddc7161f95c09c4e1eb0ada0129c4f3104ef2a6b8d26039f40f6e8e0  lakefile.toml
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  lean-toolchain
21451e2abffb5a49322fc0011dc03f81f9cf8d9a1eaede11834ceca330e81e67  Marking.lean
97a86dd1c055d7a572fb92db40d998dd7c5abe473dd1eb9a434b6fb711f196e5  Obstructions.lean
69d0cfbdf8cfd8928667f308cff608fbc4400f4ac19a008192c63cc5c000c8da  Profiles.lean
48b0ef801f48e6d1cdaae8097349a984c54c9f1ad523b9b9c53cee6dea8c3192  README.md
57124592cef164da36693651183c3ad3badc923de2eaf791a6ff614f65e3c60e  ResearchLog.zh.md
00da43731f2e7ecdadfac82c2e870437efb260b609fab8390be5e7ed6a19e922  Rigidity.lean
2e6a3b7790471d55518d9fd47b2bc3efee072f5fb86072d2447e556f21c207ed  Rigidity.zh.md
dec97ffc641ecd2655e8e2da57f99f78f387ca288410866d24f218628807c9cc  Slopes.lean
f790015a4597645c26e3b395afe9f657de7cc89e52329f68bad0a3d788cbcd09  SourceBridge.zh.md
712e48894a80c5c55f0c4be03e1dbd364cd63eb6f6a6ce95d03f41555c6add37  Sources.md
3df0ff58c2f1983ed231836ed146a546bef21e82bc5d1af508973f0c392af222  Spectral.lean
67cb9baf8a8038d7672006dc21004a46b61a5a704efa841632a37c7ebb33e254  TraceBridge.lean
ad959f6429794e888d026375f0d9fa652d09bd5c415de83870efe71db3815d8b  verify.py
9e4b512c609e38aeaae28b56e4b3e135d390bdf8d47875e437fc5d2952f5a7fc  verify_gaussian.py
2dbbaff42c2018791ecb736565800e18fc55826cfa17b15784bb5f16a1580640  Windows.lean
~~~
