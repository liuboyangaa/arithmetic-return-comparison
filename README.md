# Arithmetic return comparison

[中文证明与五阶段结论](Comparison.zh.md) · [研究续记与反向核查](ResearchLog.zh.md) · [原文依据](Sources.md) · [Verification record](Verification.md)

A comparison of the Gaussian arithmetic curve in [constantterm/gln](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28896-L28929) and the marked arithmetic tensor curve of [OpenAI, volume I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L26342-L26365). This repository contains a relative mathematical argument and a standalone Lean 4 verification of the comparison steps under explicit hypotheses. **Full geometric equivalence remains open here.** An additional [source-level Lean development](SourceBridge.zh.md) imports the pinned Gaussian modules directly. The tensor-curve inputs are read from the paper.

## How much of the category is forced by given objects?

One [free block](Gaussian/FreeBlock.lean) generates the chosen Gaussian category under finite sums, tensor products, the unit and subquotients. [No countable list](Gaussian/TensorGeneration.lean) generates the whole relatively closed arithmetic system on either side of the generic fiber functor.

Conversely, inside that system [paired full subcategories](Gaussian/PairedRestriction.lean) can retain any two countable lists and all their subquotients, finite sums, tensor products, subobject orders and morphisms. The restricted generic fiber functor is exact. These proper subcategories satisfy the same countable presentation test as the Gaussian category. This identifies a limit of the obstruction. It gives no equivalence of the smaller categories. See the [proof and source checks](GeneratedCategories.zh.md).

## The specified categories differ even as ordinary categories

For each original Gaussian World, use the realization G in the converse of hasCode_iff. On the arithmetic side take A and C after the relative closure used in ATC I. [PlainSeparation](Gaussian/PlainSeparation.lean) rules out ordinary equivalence of the coherent categories, the generic categories and the full subcategories of bundles. For the first two comparisons it rules out contravariant equivalence too. The comparison need not preserve rank, degree, tensor, marks or an exact structure.

Every Gaussian object is a subquotient of one of countably many objects. An additive strictly positive real rank gives only [finitely many simple factors above each positive threshold](Gaussian/FiniteSimpleSpectrum.lean) in a fixed object. The arithmetic generic category has invertibles of uncountably many ranks, all simple. [Extremal epimorphisms](Gaussian/BundleReconstruction.lean) recover the relevant property from bundles alone. [QuotientComparison](Gaussian/QuotientComparison.lean) identifies which Serre quotients preserve the obstruction and gives necessary conditions on the remaining tensor ideals.

The Gaussian side uses the original implementation. The [ATC interface](Gaussian/RelativeSystem.lean) is instantiated from the paper in [the proof and scope note](PlainCategories.zh.md). The Lean project does not reprove existence of the arithmetic system. This separates the chosen whole auxiliary categories. Whether the underlying geometries determine those categories, and whether smaller common realizations agree, remain open.

## Integer scalar tests recover the marking

The [moving test](Gaussian/RelativeTests.lean) allows fresh extensions, matrix rules and a nonzero divisor-bounded intertwiner for every finite family of admissible integer diagonal sequences. Given a rule on the first marking and the stated ambient hypotheses, this is [equivalent](Gaussian/IntegerEquivalence.lean) to one Galois alignment of all weighted readings, including infinity. It constructs a matrix rule on the second marking preserving the entire rational matrix action.

Under a common Tied projection and an exact reference, the [exact price](Gaussian/TiedEquivalence.lean) is first-return stability with the rational weights at every finite prime and agreement at infinity. [Fixed rules](Gaussian/MovingOverlap.lean) can fail even on the same marking by a parity change of sample dimensions. [Proof and limits](IntegerTests.zh.md). The tests have not been deduced for arbitrary independent Base structures.

## Testing all pointed local maps together

Under the stated native hypotheses, [finite joint tests](Gaussian/JointDiagrams.lean) characterize a single compatible isomorphism satisfying any family of point constraints with continuous targets and a shared compact parameter. [Recognition](Gaussian/JointRecognition.lean) preserves the limiting function itself. [Compactness](Gaussian/JointCompact.lean) of the set of compatible functions requires no separation hypothesis on the derived group.

This includes every original [finite and real local map](Gaussian/JointPlaces.lean), with one conjugator per place. Both kernel conjugators and [unrestricted conjugators](Gaussian/JointRotations.lean) are covered. Under an extra separation hypothesis and assuming a global comparison exists, failure for the pointed version has a [finite witness at one place](Gaussian/JointObstruction.lean), uniform over all compatible comparisons. [Scope and the unresolved ramified case](JointDiagrams.zh.md).

## A finite tuple criterion for the full group

[The mixed trace theorem](Gaussian/TraceInclusion.lean) characterizes existence of a compatible topological isomorphism by one-sided approximation of finite tuples, using the original rational labels on products of the form $xy z^{-1}$. Under the stated native hypotheses this needs no separation assumption on either derived group. [The equivalent obstruction](Gaussian/TraceGap.lean) would exclude every compatible map. No nonzero gap between the two source theories has been exhibited.

The [sparse version](Gaussian/MixedCriterion.lean) permits arbitrary finite exclusions and distinct primes in each tuple. An independent [Galois rigidity lemma](Gaussian/RationalRigidity.lean) turns elementwise conjugacy into simultaneous conjugacy without a continuity assumption on the two homomorphisms. [Proof, assumptions and scope](MixedTests.zh.md).

## Lifting to the original groups over every closed procyclic Galois subgroup

[The lifting theorem](Gaussian/CyclicLifts.lean) produces a quotient comparison with a whole family of lifts. [A single conjugation](Gaussian/CyclicUniversality.lean) transports the family to every quotient comparison passing the rational tests. No kernel separation is required. Its lifts to the full inverse images of all closed procyclic Galois subgroups agree on the identity component and preserve the specified Weil projection. They preserve all labels over every eligible field, including labels for which no descent hypothesis is imposed. [Proof and limitations](CyclicLifts.zh.md).

[The space of quotient comparisons](Gaussian/QuotientCompact.lean) is a compact orbit under the original target Weil kernel. [Closed diagrams](Gaussian/QuotientDiagrams.lean) can be imposed simultaneously exactly when each finite subfamily can be imposed jointly. This compactness statement concerns maps of the quotients. Compatibility of the lifts on larger intersections, multiplication across distinct procyclic subgroups and prescribed local maps require additional arguments.

## Canonical quotient over Weil and two-sided twist obstruction

[Reduction.compare](Gaussian/UniversalComparison.lean) no longer requires a separated kernel or an auxiliary model. It identifies the largest separated-kernel quotients of the specified native models over their fixed Weil group. For every eligible field a label descends on one side exactly when it descends on the other, exactly when all paired representatives read the same value. [Proof and remaining inputs](Reduction.zh.md).

The categorical obstruction now allows a separate invertible twist for every binary tensor product in **either** direction, both for the specified coherent categories and for the specified generic quotients. See [the proof for inverse functors](ReverseTwists.zh.md) and the hypotheses of [ReverseTwistObstruction](Gaussian/ReverseTwistObstruction.lean). The full translation of the ATC paper and any assertion for arbitrary realizations remain open.

## Intrinsic tests, independent twists and the Serre quotient

[Two nested sequences](FiberSeparation.zh.md) distinguish the specified coherent categories without fixing numerical data. [The coherent obstruction](Gaussian/WithoutPlaces.lean) needs no place. In the forward direction it survives independent invertible twists at each tensor product. For the generic comparison we construct the abelian monoidal rank-zero Serre quotient on the Gaussian side. No map from the ATC generic category to that quotient can satisfy even the weak object rules of [MovingDoubles](Gaussian/MovingDoubles.lean). This uses just two instances of the constant-sequence consequence of relative closure. See [WorldFibers](Gaussian/WorldFibers.lean) for the concrete targets and the source hypotheses. This result does not identify an arbitrary realization of a code with that target.

## A separation theorem for the two auxiliary categories

There is **no equivalence in either direction matching binary tensor products even up to independently chosen object isomorphisms** between the concrete gln finite-shape coherent category and a category satisfying the stated consequences of relative closure with a positive finite place. No rank, degree, marking or comparison map is fixed. [WorldSeparation](Gaussian/WorldSeparation.lean) specializes to the original Gaussian types. [Proof and scope](CategorySeparation.zh.md) give the paper-to-hypothesis argument for the ATC side. This comparison concerns the specified auxiliary categories, leaving open what descends to the underlying geometry and what happens for other realizations of the same code.

## Fixed Weil quotient and native labels

[Native comparison](NativeComparison.zh.md) uses the original gln group and label types. With the rational finite-place laws, shape, rational foundations, a common prescribed Weil quotient and a separation condition on one derived group, one comparison matches all field labels for which the stated finite-place inputs hold. The arithmetic power criterion is derived inside Lean. [Closed diagrams](Gaussian/NativeDiagrams.lean) explain the extra compatibility needed across levels. Applying the result to the tensor-curve paper still requires a translation of its data.

## Single-field extension and one-sided reconstruction

[Single-field rigidity](SingleField.zh.md) treats a **specified** map of open subgroups over a fixed Weil group. It classifies its global extensions by a centralizer quotient. An arbitrary family has one simultaneous extension exactly when every finite subfamily has one. Directedness here is by inclusion of subgroups, which reverses the usual field direction.

[One-sided reconstruction](OneModel.zh.md) transfers compact character torsion, density, and connectedness to the other side. It distinguishes the pullback projection from a prescribed projection. For the latter it proves a criterion on an unbounded set of levels, including a description of the kernel. This route uses the local datum's automorphic laws and hypotheses on the reference model.

## Independent marks and fixed Weil projections

[Independent marks](IndependentTests.zh.md) gives an all-prime first-return theorem from an arithmetic realization after extension. Within the stated rational frame, approximation one algebraic scalar at a time is equivalent to exact accuracy. A failed test gives one scalar separating every trial and every Galois relabeling. The countermodel has a matrix rule on an auxiliary trial. A matrix rule for the altered marking itself remains open.

[Fixed Weil projections](FixedWeil.zh.md) proves a necessary and sufficient rank-one condition for correcting a rational comparison to lie over a prescribed Weil group. It also gives two conditional all-field comparisons, including one with asymmetric local hypotheses. Over the rational field the second isomorphism need only preserve the specified centered irreducible labels over the fixed Weil projection. The exact ambiguity is conjugation by its kernel.

Both notes distinguish Lean theorems from paper inputs and from hypotheses still requiring verification. No conclusion of full geometric equivalence or intrinsic inequivalence follows at this stage.

## Closed extensions, marked data and global groups

[Closed extensions](ClosedExtensions.zh.md) compares two independently charted closed extensions of one Gaussian translation system, including Galois readouts and conjugacy at each place. A first realization of the final Langlands laws is still needed. The same note gives an absolute base with exact first returns at all primes, audits the hypothesis on independently marked zones and proves a categorical obstruction for models retaining specified ambient endomorphisms.

[One group map for all fields](GlobalLabels.zh.md) upgrades the original central isogeny using a separation condition on one derived group. A twisted induction argument then gives one map preserving the time splitting and every applicable Attached predicate. The two source models still require independent verification of the correspondence and group inputs.

## Character comparisons and scalar heights

[Characters](Characters.zh.md) proves recovery of represented spectra from degree-one traces and naturality on arbitrary open subgroups of the same absolute Galois group. For two data sets satisfying the separate representation correspondences from the original final interface, the positive character semirings agree, including restrictions, duals and exterior and symmetric powers. The correspondence still needs to be supplied on the two proposed geometric realizations.

[Scalar heights](ScalarHeights.zh.md) proves a dichotomy for two matrix models on a fixed Gaussian world. Either all scalar tests match after a single Galois relabelling, or one algebraic number gives a positive linear lower bound for every relabelling and every matrix realization of those zones. The dichotomy alone does not select a case for the two source geometries.

## Ramification and evaluation on the original rows

[Results R1–R4](Ramification.zh.md) give a filtered local Weil quotient, the full projected measures away from the identity, and uniqueness from the compatible Lie or finite towers. [ExactRow](Gaussian/ExactRow.lean) identifies the full stabilizer of almost every crossing row with the decomposition group of the unique geometric point read from its operator evaluations, for every original Gaussian base and prime. This says nothing by itself about the equality of the two measures on a single row or the extra Zones marking.

## Periodic places and actual towers

[Geometric comparison G1–G4](GeometricPoints.zh.md) proves unique equivariant marking for all periodic geometric places at each prime and at infinity. [all_geometric_points](Gaussian/InfinitePoints.lean) applies to any original Gaussian base. For each completion of a finite place the projected positive-step law is exactly normalized coset Haar after dividing by $\log p$. Connected components of a homogeneous orbit are identified with the decomposition-group quotient under the readings hypothesis. [Inverse limits](Gaussian/RecoveredSpaces.lean) recover the actual periodic places from Lie layers and the arithmetic quotient places from finite layers. The proof separates geometric places, measurable crossing rows and independently marked points.

## Return probabilities at ramified primes

[Measured comparison M1–M4](Measured.zh.md) identifies the full projected law conditional on the reconstructed place, including ramified levels. On the original crossing space, [gaussian_measured](Gaussian/Relative.lean) gives equivalence of measure classes and total variation at most $p^{-j}/2$ simultaneously for all positive steps $j$, almost everywhere. [pointwise_iff](Gaussian/Pointwise.lean) characterizes exact equality by measurability with respect to the reconstructed place on every finite observation. [base_below_iff](Gaussian/Stability.lean) reduces agreement of an independent marking and the order functions to one-sided inequalities of local divisor orders at a single positive step per prime.

## Finite extensions, embeddings and simultaneous returns

[Classification.lean](Gaussian/Classification.lean) and [Components.lean](Gaussian/Components.lean) apply to every original Gaussian Base. They classify all finite overfields in the original sense, identify the maximal cover field with totally disconnected time-zero group and deduce the component kernel of the Galois projection. On the whole arithmetic interval, including infinite subextensions, [Embedding.lean](Gaussian/Embedding.lean) matches field embeddings and composition. [FirstTest.lean](Gaussian/FirstTest.lean) upgrades separate first-return tests on finite Galois layers to one simultaneous action on an arbitrary family of sheets. See [C1–C4 and limits of the comparison](CoverComparison.zh.md). This leaves the connected part of the global group and the comparison of geometric categories open.

## Rigidity of the Galois projection

[Projection.lean](Gaussian/Projection.lean) proves that on one Gaussian curve the original matching projections form a single orbit under a unique simultaneous conjugation by the absolute Galois group of the rationals. One element works for all primes and all levels. At the group-theoretic core, mutual transport of the two fixed fields for each group element implies unique global conjugacy if the first map is onto. The [proof of R1–R3](Rigidity.zh.md) includes the arithmetic construction that couples the finite tests.

[Base.lean](Gaussian/Base.lean) proves equality for the same fixed zones under the original weak Tied relation. [Ambiguity.lean](Gaussian/Ambiguity.lean) shows that Tied alone cannot force exact first returns. [Profiles.lean](Gaussian/Profiles.lean) tests **every** matching projection for a family of independently relabelled zones. The counterexample concerns Tied. It supplies no new ultramatrix structure and does not settle equivalence of the two original geometries.

## Gaussian theorem in Lean

[Gaussian/Main.lean](Gaussian/Main.lean) proves `gaussian_return` and `compare_at_prime` using the upstream definition [Matches](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/Conductors/Defs.lean#L17-L22) in its original curve context. For every prime, including 2 and 3, the weighted almost-everywhere result reconstructs a unique absolute place and the full projected stabilizer. It needs no separate hypothesis of surjectivity, a chosen place, support concentration or the Riemann hypothesis. The last input is obtained from the pinned project's own proof. Matches itself includes arithmetic and large-prime congruence hypotheses.

[Closed.lean](Gaussian/Closed.lean) proves a residue lifting criterion for every closed subgroup, with an intersection theorem for directed towers. [Inertia.lean](Gaussian/Inertia.lean) identifies the inertia image even over infinite Galois extensions and proves the classification of natural maps on the original absolute places. [The source-level proof](SourceBridge.zh.md) separates this result from identification of an independent zone mark and describes the conditional tensor-curve interface.

## Main theorem in the written comparison

Fix an algebraic closure of the rationals, a prime $p$, arithmetic Frobenius and the time coordinate $\log p$. Given the source results listed in [Sources.md](Sources.md), for almost every Gaussian place with respect to its curve weight at $p$ there is a unique prolongation $w$ such that the image of its stabilizer under time and Galois is

$$
\lbrace (j\log p,\sigma): j\in\mathbf Z,\ \sigma\in\Gamma_w,\ r_w(\sigma)=j\rbrace .
$$

Here $r_w$ is the residue exponent in the profinite completion of the integers. This is also the image at every tensor-curve point marked by $w$. Dividing each orbit by the kernel of its motion projection gives a unique pointed equivariant homeomorphism. The equality precedes passage to finite covers. It gives simultaneous inertia actions, the arithmetic Frobenius on their orbits and the labelled arrows of every finite sheet system, including ramified and non-normal covers.

To reconstruct the subgroup we use permutation traces and cyclotomic characters, separate different prolongations by Kummer characters after taking powers into their domain, then apply a finite conjugacy-cover argument. An independent mark specified only modulo the **normal closure** of all inertia groups is determined up to the orbit of that closure. The paper proves this precision is sharp for that test.

## An independently selected place

[Disjoint.lean](Disjoint.lean) proves that a nonidentity Galois element cannot preserve two inequivalent nontrivial absolute values on an algebraic closure of the rationals. A direct proof interpolates monic polynomials and uses the count of distinct roots. This classical separation statement also applies to nonidentity inertia elements.

[Anchored.lean](Anchored.lean) proves a second reconstruction theorem. Given first-slice containment at the chosen mark, it needs only one direction of the open-subgroup tests at one positive multiple of each finite observation's order. The local clock and conjugator properties refer only to the reference group. No Kummer marker family appears in this route. [The research log](ResearchLog.zh.md) details the proof, dependencies and limits of the reduction.

## Direct Gaussian imports

The [Gaussian source bridge](SourceBridge.zh.md) checks statements against the upstream Galois, prime, divisor, Frobenius and conductor types. The first six modules verify the one-sided reconstruction starting from the conductor setting, compact slices, the marked first-slice inclusion and a concentration condition. They also identify the law of the independent mark. The distinction between a single point and the closed normal subgroup generated by all inertia groups over the same prime is essential.

## Rigidity of natural maps

Keep only the functor $A\mapsto I_w\backslash A$ on finite continuous Galois sets and all equivariant maps. In [Theorem A′, Section 2.3](Comparison.zh.md) we classify **all** natural transformations between two such functors.

$$
\mathrm{Nat}(I_w\backslash -, I_v\backslash -)
\simeq I_v\backslash\lbrace a\in\Gamma : aw=v\rbrace .
$$

Even without assuming invertibility or Frobenius compatibility, every such map is an isomorphism and intertwines Frobenius. There are no maps across distinct rational primes. The automorphism group is the profinite completion of the integers. A common integer power of Frobenius suffices on any prescribed finite list of covers.

A single finite cover detects the obstruction to aligning two different marks with one target while respecting both quotient maps from the same sheets. This does not assert that the two marks differ in either original construction. The arithmetic input separating distinct inertia groups is proved in writing by a quadratic extension ramified at one place and split at the other. The standalone theorem isolates this input as a hypothesis. The Gaussian development now proves it directly using cyclotomic ramification and separation of places. An alternative argument assuming compatibility with the first return avoids this extra hypothesis.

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

For the Gaussian part, prepare the full mathlib cache and a separate checkout of [gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) with original line endings. After the standalone checks run the following, pointing to that checkout.

~~~sh
lake env python verify_gaussian.py --gln ../gln --fresh
~~~

The [pinned module manifest](GaussianSources.json) includes per-file hashes. The [source audit](Gaussian/Audit.lean) is separate from the standalone build. No copy of the upstream repository is redistributed.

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
