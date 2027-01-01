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
| Original gln source graph | 259 files, pinned to [9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) |
| New source-specific modules | 6 proof modules plus their audit |
| Strict compilation and dependency reports | 37 of 37 pass, only the three standard dependencies above |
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
d3763c5f3d18e2816a92dac4614ff12a1a04ebe12a220c6609bf4ddc371b1f13  Comparison.zh.md
252c52084970c86600566fe8991855acc5655dbc4d54f0905629b91872a5fa58  Covers.lean
a212137b9baa980d2615f90e98367f21a021ad5e345fffafd2d953560af98a05  Disjoint.lean
52ffb20975018dfdda7f64e34867897d666b7aa67ce29621649ef5d4cf5867ef  Gaussian/Audit.lean
a6a4f9d59544e3de3dbc5b61425cc416522fe1905a4227b48c9bc489c76ac7e7  Gaussian/Cyclotomic.lean
98a139137a65697342aa1ec882ad6e27bb0193be103060917b3f91a423607f54  Gaussian/Local.lean
d5f662886621e46525956ad7f24f7a3d77d216b1af361ef0465c52fe949b53f8  Gaussian/Places.lean
602e69eb540175e3b344979d3e267000aafd2f4970120f66d53a63b21ccb684b  Gaussian/Positive.lean
cf98a58142a250c03816c3e2e6466299bbfb8f217a292205565d55f141a8330a  Gaussian/Transfer.lean
69789957e4e7c0244a735d1c199eeb88ea6d348501e82a61fb67d373d626ef22  Gaussian/Zones.lean
ae3f67b2b118787aef32de0ebcfe1d9f70c6e937d543f7ff5c39d351c0d60fe8  GaussianSources.json
80f035bf6caeeb6f53a7b4190863c0125a5b5fed6ada0b9090d67a5a63c22755  Global.lean
aa4c4e618fb65c7cef73dfa73740f3eadc0ed6f0d75ed2379135c5e7d7724952  lake-manifest.json
85eda9bfddc7161f95c09c4e1eb0ada0129c4f3104ef2a6b8d26039f40f6e8e0  lakefile.toml
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  lean-toolchain
21451e2abffb5a49322fc0011dc03f81f9cf8d9a1eaede11834ceca330e81e67  Marking.lean
97a86dd1c055d7a572fb92db40d998dd7c5abe473dd1eb9a434b6fb711f196e5  Obstructions.lean
69d0cfbdf8cfd8928667f308cff608fbc4400f4ac19a008192c63cc5c000c8da  Profiles.lean
87151072dff2ad38f32926ab25e80eba79a4f64e2d69cd36eece12f6ab26aca7  README.md
50d4b6c0c18213b20c17fb4ea50d7e808761bba98b30f4e57fa91e1c0d7d5694  ResearchLog.zh.md
00da43731f2e7ecdadfac82c2e870437efb260b609fab8390be5e7ed6a19e922  Rigidity.lean
dec97ffc641ecd2655e8e2da57f99f78f387ca288410866d24f218628807c9cc  Slopes.lean
156aed3c4a8773cdf24c069b8a2c6c64b9198cbe7b6214dbbf23fdabf34caabc  SourceBridge.zh.md
5ea98ef4ca970208a6176cf4b6cfc9135f6f3a154e64b1541f769d712ea0284d  Sources.md
3df0ff58c2f1983ed231836ed146a546bef21e82bc5d1af508973f0c392af222  Spectral.lean
67cb9baf8a8038d7672006dc21004a46b61a5a704efa841632a37c7ebb33e254  TraceBridge.lean
ad959f6429794e888d026375f0d9fa652d09bd5c415de83870efe71db3815d8b  verify.py
9e4b512c609e38aeaae28b56e4b3e135d390bdf8d47875e437fc5d2952f5a7fc  verify_gaussian.py
2dbbaff42c2018791ecb736565800e18fc55826cfa17b15784bb5f16a1580640  Windows.lean
~~~
