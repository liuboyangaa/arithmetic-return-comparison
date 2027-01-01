# Verification record

The final snapshot was checked with Lean 4.34.1 on Windows. The published Lake manifest pins mathlib to [d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). Source dependencies were staged from archives of the pinned revisions. Precompiled mathlib objects were taken from the matching cache.

| Check | Result |
|---|---|
| Strict Lake build with warnings treated as errors | Pass, 13 proof modules and the audit module |
| Theorem audit | Pass, 137 out of 137 printed dependency reports |
| Allowed theorem dependencies | Only propext, Classical.choice and Quot.sound |
| Source scan | Pass, no proof placeholders, custom axioms, native decision shortcut or unsafe declaration in the Lean sources |
| Replay of the 14 project modules with leanchecker | Pass |
| Fresh kernel replay of Audit and its transitive imports | Pass |
| Separate build of the distribution in a new directory | Pass, including the full audit and ordinary module replay |

For the clean copy, Lake's local package override file selected the already staged dependencies. The published Lake configuration and manifest were used unchanged in that copy. No local package override is included here. Re-downloading the entire dependency graph on a second machine has not been tested.

To rerun after preparing the dependencies, use the following command.

~~~sh
python verify.py --fresh
~~~

The script also accepts a run without the final flag, which omits the additional replay from the empty kernel environment. These are in-kernel checks with Lean's toolchain. They do not provide a second implementation of the kernel.

## Scope of the audit

The Lean statements quantify over explicit input data. An axiom audit checks the proofs of these implications. It cannot establish the existence of either source geometry, the arithmetic realization of the residue and quadratic splitting witnesses, or the analytic estimates translating the two explicit formulas. The [mathematical argument](Comparison.zh.md) and [source map](Sources.md) describe those steps separately. The two external projects have not been reconstructed or verified as dependencies.

## Rigidity checks

The 21 new theorem declarations appear in [Rigidity.lean](Rigidity.lean). The other 116 theorem declarations remain in the original twelve proof modules. Both builds use these same source files. The natural-map classification for general compact groups is separate from the arithmetic separation hypothesis. The latter is used in `branch_rigidity` and `square_criterion`. The alternative `forced_by_step` uses preservation of the first return instead.

## File digests

SHA-256 over the distribution bytes, excluding this record. The text files use UTF-8 and LF line endings.

~~~text
26fc52e265fdbe3377441010cae52e02970a9c72a2c1e2c0634995b7fb777304  Arithmetic.lean
af83dfa01d5fe90eede428392a397a3c5b71c5941de03a63b7694b0f49b20e17  Audit.lean
da0476fcccdca3ec069f1586a3271415953dba94307e9af879b4c1057ab7d4a1  ClassMass.lean
f6126e924cc8af392ee6b8cc895aa2ee6461f55d09c693b0e1092207aa456872  Comparison.lean
b407f0d96b495efb197efaf14e0fa26f6335cee3f3f9a2d3ae737887268dfefd  Comparison.zh.md
252c52084970c86600566fe8991855acc5655dbc4d54f0905629b91872a5fa58  Covers.lean
80f035bf6caeeb6f53a7b4190863c0125a5b5fed6ada0b9090d67a5a63c22755  Global.lean
aa4c4e618fb65c7cef73dfa73740f3eadc0ed6f0d75ed2379135c5e7d7724952  lake-manifest.json
4d8db83d82afee3390f237a01dde980fbd5159dbbb1f1fe5d76b35887eed37c0  lakefile.toml
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  lean-toolchain
21451e2abffb5a49322fc0011dc03f81f9cf8d9a1eaede11834ceca330e81e67  Marking.lean
97a86dd1c055d7a572fb92db40d998dd7c5abe473dd1eb9a434b6fb711f196e5  Obstructions.lean
69d0cfbdf8cfd8928667f308cff608fbc4400f4ac19a008192c63cc5c000c8da  Profiles.lean
56f8b8dbd014274a6d6739b8b9b031756eb374f31a9b6970944027db6aaaf2ed  README.md
00da43731f2e7ecdadfac82c2e870437efb260b609fab8390be5e7ed6a19e922  Rigidity.lean
dec97ffc641ecd2655e8e2da57f99f78f387ca288410866d24f218628807c9cc  Slopes.lean
e1983b9a0af57785c2a4ed860ed7951449dbd413b64b61292a55791227dbbaa5  Sources.md
3df0ff58c2f1983ed231836ed146a546bef21e82bc5d1af508973f0c392af222  Spectral.lean
67cb9baf8a8038d7672006dc21004a46b61a5a704efa841632a37c7ebb33e254  TraceBridge.lean
ad959f6429794e888d026375f0d9fa652d09bd5c415de83870efe71db3815d8b  verify.py
2dbbaff42c2018791ecb736565800e18fc55826cfa17b15784bb5f16a1580640  Windows.lean
~~~
