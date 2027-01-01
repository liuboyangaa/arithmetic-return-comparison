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
| Original gln source graph | 899 files, pinned to [9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) |
| New source-specific modules | 17 proof modules plus their audit |
| Strict compilation and dependency reports | 104 of 104 pass, only the three standard dependencies above |
| Kernel replay | All bridge modules passed, plus a fresh replay of Gaussian.Audit and its full import graph |
| Separate build | Published Lean sources recompiled with the staged upstream objects, dependency audit and ordinary replay passed |

The [source verification script](verify_gaussian.py) is an additional check. It uses a full mathlib cache at the same revision. The gln sources were compiled locally from the pinned archive with the upstream options for the two imported roots. The clean bridge build used the same compiled gln objects. The public script can either rebuild them or reuse them. The fresh replay used the working tree with identical Lean source text modulo line endings. It covers the imported declarations, including mathlib. This check does not certify the entire gln repository or the tensor-curve paper. Scope, mathematical inputs and dependencies are documented in the [source bridge](SourceBridge.zh.md).

## File digests

SHA-256 over the distribution bytes, excluding this record.

~~~text
180d42b1590f0b2744d6347e7c363a68ba1b7a5956adc28f8a830cd64f5821fe  Anchored.lean
26fc52e265fdbe3377441010cae52e02970a9c72a2c1e2c0634995b7fb777304  Arithmetic.lean
75905d5f60101d6d79e7e9ab395b1333340c4be12720967c5397c083985b1d8b  Audit.lean
da0476fcccdca3ec069f1586a3271415953dba94307e9af879b4c1057ab7d4a1  ClassMass.lean
f6126e924cc8af392ee6b8cc895aa2ee6461f55d09c693b0e1092207aa456872  Comparison.lean
6f5fa8b61b9cf3f34e0d227b9f4c47f7fa0cb20db1dac03405bac8879a4f0df2  Comparison.zh.md
252c52084970c86600566fe8991855acc5655dbc4d54f0905629b91872a5fa58  Covers.lean
a212137b9baa980d2615f90e98367f21a021ad5e345fffafd2d953560af98a05  Disjoint.lean
f900f0fbf29becb55d3574654fa17e7c3deb87e727de66e3d5d3be85b88e0054  Gaussian/Audit.lean
f74f15ca0ea6feae5718f26c6fc7963dd12c0538cefa72085823d884b636ed03  Gaussian/Closed.lean
61247a48c3782e0221c373b16c003158e0eeb01f816844685e15ad7a7175c80d  Gaussian/Concentration.lean
7175fbc9bc5c468fa5a4ae6d5bdbc4378b1fd9ddd5cec956bdd90f6b54c8a865  Gaussian/Curve.lean
a6a4f9d59544e3de3dbc5b61425cc416522fe1905a4227b48c9bc489c76ac7e7  Gaussian/Cyclotomic.lean
cf9af5652863f8551e0acc78a01a75c2145d1622b2c277ce7adc8ed6f3524906  Gaussian/Inertia.lean
98a139137a65697342aa1ec882ad6e27bb0193be103060917b3f91a423607f54  Gaussian/Local.lean
6e57e1da4d77718c3d59ecd254025a1ee3fba6ad3cdddedba311d4e32384d94c  Gaussian/Main.lean
9d952df19352f0bf8003e8cb2e56f04f8b94d585351e860ded7e1df4a58e2b50  Gaussian/Mixed.lean
733c226cf58021225948b8818d2d8d628750ac3e1cfc7f7d0dd89e4461a40ba7  Gaussian/Motion.lean
d5f662886621e46525956ad7f24f7a3d77d216b1af361ef0465c52fe949b53f8  Gaussian/Places.lean
4aa677f3cc382272a79e72797336ef47f67ea49ae9fecc684e661a7db4aa9aa2  Gaussian/Pole.lean
602e69eb540175e3b344979d3e267000aafd2f4970120f66d53a63b21ccb684b  Gaussian/Positive.lean
c25f4f5c2bfc70c1b1c5444eff83317c5ab2f2ab0ade107c2f8cd6e5895bc720  Gaussian/Reconstruction.lean
eb0b71cb9c284b7bce95986aa3100189f8c4f820a0f355f11aa7a59901a8f384  Gaussian/Reverse.lean
7c5664f9ed407007b0d09261cc334f9e2390820c0b6fab3c1f1ee4667e752e7c  Gaussian/Support.lean
cf98a58142a250c03816c3e2e6466299bbfb8f217a292205565d55f141a8330a  Gaussian/Transfer.lean
69789957e4e7c0244a735d1c199eeb88ea6d348501e82a61fb67d373d626ef22  Gaussian/Zones.lean
0577ccd09a81626aea4d49596da902545f32b5662b622eb96e74caa38ffcbbb9  GaussianSources.json
80f035bf6caeeb6f53a7b4190863c0125a5b5fed6ada0b9090d67a5a63c22755  Global.lean
aa4c4e618fb65c7cef73dfa73740f3eadc0ed6f0d75ed2379135c5e7d7724952  lake-manifest.json
85eda9bfddc7161f95c09c4e1eb0ada0129c4f3104ef2a6b8d26039f40f6e8e0  lakefile.toml
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  lean-toolchain
21451e2abffb5a49322fc0011dc03f81f9cf8d9a1eaede11834ceca330e81e67  Marking.lean
97a86dd1c055d7a572fb92db40d998dd7c5abe473dd1eb9a434b6fb711f196e5  Obstructions.lean
69d0cfbdf8cfd8928667f308cff608fbc4400f4ac19a008192c63cc5c000c8da  Profiles.lean
e50b25d7af61367560f6031336f2f96662ddc962037cb5ca73833ef48e4df9ff  README.md
5d44e45e982ac2abe79b65764d8b0b84ee2010d77642aa7e24029fe6a067a77b  ResearchLog.zh.md
00da43731f2e7ecdadfac82c2e870437efb260b609fab8390be5e7ed6a19e922  Rigidity.lean
dec97ffc641ecd2655e8e2da57f99f78f387ca288410866d24f218628807c9cc  Slopes.lean
6d130499d45d959131cebf1a1a4992e5de75fe17ec1519d53ee877eb0795e233  SourceBridge.zh.md
7c74d00e1951d15d078cca7d60e90d2e4e74d35cb8b469fc27b1d1e93722eca8  Sources.md
3df0ff58c2f1983ed231836ed146a546bef21e82bc5d1af508973f0c392af222  Spectral.lean
67cb9baf8a8038d7672006dc21004a46b61a5a704efa841632a37c7ebb33e254  TraceBridge.lean
ad959f6429794e888d026375f0d9fa652d09bd5c415de83870efe71db3815d8b  verify.py
9e4b512c609e38aeaae28b56e4b3e135d390bdf8d47875e437fc5d2952f5a7fc  verify_gaussian.py
2dbbaff42c2018791ecb736565800e18fc55826cfa17b15784bb5f16a1580640  Windows.lean
~~~
