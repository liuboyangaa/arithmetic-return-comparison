# Arithmetic return comparison

[中文证明与五阶段结论](Comparison.zh.md) · [研究续记与反向核查](ResearchLog.zh.md) · [原文依据](Sources.md) · [Verification record](Verification.md)

A comparison of the Gaussian arithmetic curve in [constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28896-L28929) and the marked arithmetic tensor curve of [OpenAI, volume I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26365). This repository contains a relative mathematical argument and a standalone Lean 4 verification of the comparison steps under explicit hypotheses. **Full geometric equivalence remains open here.** The two upstream theories are not imported into Lean.

## Main theorem

Fix an algebraic closure of the rationals, a prime $p$, arithmetic Frobenius and the time coordinate $\log p$. Given the source results listed in [Sources.md](Sources.md), for almost every Gaussian place with respect to its curve weight at $p$ there is a unique prolongation $w$ such that the image of its stabilizer under time and Galois is

$$
\lbrace (j\log p,\sigma): j\in\mathbf Z,\ \sigma\in\Gamma_w,\ r_w(\sigma)=j\rbrace .
$$

Here $r_w$ is the residue exponent in the profinite completion of the integers. This is also the image at every tensor-curve point marked by $w$. Dividing each orbit by the kernel of its motion projection gives a unique pointed equivariant homeomorphism. The equality precedes passage to finite covers. It gives simultaneous inertia actions, the arithmetic Frobenius on their orbits and the labelled arrows of every finite sheet system, including ramified and non-normal covers.

To reconstruct the subgroup we use permutation traces and cyclotomic characters, separate different prolongations by Kummer characters after taking powers into their domain, then apply a finite conjugacy-cover argument. An independent mark specified only modulo the **normal closure** of all inertia groups is determined up to the orbit of that closure. The paper proves this precision is sharp for that test.

## An independently selected place

[Disjoint.lean](Disjoint.lean) proves that a nonidentity Galois element cannot preserve two inequivalent nontrivial absolute values on an algebraic closure of the rationals. A direct proof interpolates monic polynomials and uses the count of distinct roots. This classical separation statement also applies to nonidentity inertia elements.

[Anchored.lean](Anchored.lean) proves a second reconstruction theorem. Given first-slice containment at the chosen mark, it needs only one direction of the open-subgroup tests at one positive multiple of each finite observation's order. The local clock and conjugator properties refer only to the reference group. No Kummer marker family appears in this route. [The research log](ResearchLog.zh.md) details the proof, dependencies and limits of the reduction.

## Rigidity of natural maps

Keep only the functor $A\mapsto I_w\backslash A$ on finite continuous Galois sets and all equivariant maps. In [Theorem A′, Section 2.3](Comparison.zh.md) we classify **all** natural transformations between two such functors.

$$
\mathrm{Nat}(I_w\backslash -, I_v\backslash -)
\simeq I_v\backslash\lbrace a\in\Gamma : aw=v\rbrace .
$$

Even without assuming invertibility or Frobenius compatibility, every such map is an isomorphism and intertwines Frobenius. There are no maps across distinct rational primes. The automorphism group is the profinite completion of the integers. A common integer power of Frobenius suffices on any prescribed finite list of covers.

A single finite cover detects the obstruction to aligning two different marks with one target while respecting both quotient maps from the same sheets. This does not assert that the two marks differ in either original construction. The arithmetic input separating distinct inertia groups is proved in writing by a quadratic extension ramified at one place and split at the other. The Lean theorem isolates this input as a hypothesis. An alternative argument assuming compatibility with the first return avoids this extra hypothesis.

## Further results and limits

* **Global and local groups.** Finite representations descend when the common quotient is the component group. A conditional lifting theorem removes a central defect given the appropriate upstream isogeny. Transferring the full Langlands data remains an additional task. A faithful six-point example separates individual conjugacy tests from simultaneous conjugacy.
* **Bundles.** The literal Gaussian total product and degree on raw subobjects obstruct a rank-preserving tensor identification and a degree-preserving essentially surjective identification, respectively. These arguments leave categories with moved representatives, subquotients and twists open.
* **Sections and intersections.** At common finite Galois levels the realized families of vanishing kernels agree as ordered families with ranks. A translated-wave argument identifies the finite-level spectral masses with the required dual convention. It yields the numerical cost of regular kernels, successive modifications and separated intersections under the two source formulas. This does not identify general cohomology objects or the two underlying spaces.

## Reproduce

Use the version of Lean in `lean-toolchain` and the mathlib revision pinned in `lake-manifest.json`. In a new checkout, fetch the pinned dependencies and matching prebuilt mathlib cache, then run the checks.

```sh
lake exe cache get
lake build
python verify.py --fresh
```

Python 3.10 or newer is sufficient. The first command may use substantial disk space. A narrower cache can be requested for the mathlib modules imported by the Lean files. The verification script runs the strict build, checks the dependency report for every theorem and replays the declarations. The optional `--fresh` includes imports in the replay. This is Lean's own kernel, not an independent implementation.

| Module | Reading guide |
|---|---|
| [Comparison](Comparison.lean) | `TraceData.recover`, `same_place`, `inertia_at_level`, `reconstruct`, `marked_comparison` |
| [Arithmetic](Arithmetic.lean) | Exact clock order and `ResidueInput.marker` |
| [Covers](Covers.lean) | Arrow naturality, products, branches and the lift-independent step |
| [TraceBridge](TraceBridge.lean) | `SliceInput.toTrace` and `measured_comparison` |
| [ClassMass](ClassMass.lean) | A single permutation character detects each finite class on the scalar fibre |
| [Marking](Marking.lean) | `weakMark_iff` and `fixed_mark` |
| [Rigidity](Rigidity.lean) | `branch_parametrization`, `branch_rigidity`, `square_criterion`, `forced_by_step`, `finite_power`, `no_branch_map` |
| [Global](Global.lean) | Discrete descent, central defect, simultaneous conjugacy |
| [Obstructions](Obstructions.lean) | Finite joint-test and invisible-isotropy countermodels |
| [Windows](Windows.lean) | `raw_tensor_no_map`, degree obstruction, order recovery and distance |
| [Profiles](Profiles.lean) | `profileIso` and its uniqueness, composition and rank laws |
| [Slopes](Slopes.lean) | All widths versus nonnegative widths, with a sharp counterexample |
| [Spectral](Spectral.lean) | `match_waves`, `regular_and_cost`, `modification_pairing` and polarization |
| [Disjoint](Disjoint.lean) | Two independent absolute values and normalized-place uniqueness |
| [Anchored](Anchored.lean) | One-sided cofinal tests and recovery at an exact independent mark |
| [Audit](Audit.lean) | Explicit axiom queries for every theorem |

The main analytic inputs are the [Gaussian positive-time formula](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Zeros/EulerProduct/ExplicitFormula.lean#L104-L122) and the [tensor-curve wave formula](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L17607-L17618). The text explains the deduction of the Lean hypotheses from these statements. This independent comparison makes no claim of endorsement by either source.
