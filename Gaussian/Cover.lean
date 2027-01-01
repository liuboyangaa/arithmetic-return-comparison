import Gaussian.Sparse
import GaussianModel.LanglandsGroup.Group.FrobeniusExistence

/-! The Galois clause of Same, on the original cover and original
Frobenius predicates. No absolute cover or labels are needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.Conductors (Matches)

variable {L L' D D' : Lin} [World L] [World L'] [World D] [World D']
  {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow}
  {N : Cover Θ Z} {N' : Cover Θ' Z'} {γ : Z →ₜ* GalQ} {δ : Z' →ₜ* GalQ}

def CoversGal (N : Cover Θ Z) (γ : Z →ₜ* GalQ) : Prop :=
  ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ p : Nat.Primes in cofinite, ∀ z, IsFrobenius N p z →
    ∃ σ, Motives.IsFrobenius p σ ∧ σ⁻¹ * γ z ∈ U

variable [Sheaves D] [Places D] [Integers.Large L] {R : Realisation N D}

theorem matches_of_cover (R : Realisation N D) (test : CoversGal N γ) :
    Matches γ R.curve := by
  have := Zeros.riemann Main.riemann
  have ar := Motives.GaloisCurveConstruction.arithmetic R
  apply matches_of_samples ar
  intro U o
  filter_upwards [test U o] with p ok
  have := positive_law ar p
  refine Filter.Eventually.frequently ?_
  filter_upwards [law_length ar p] with x len
  obtain ⟨z, m, e⟩ := len.mem
  exact ⟨z, m, e, ok z (isFrobenius_of_stab R len m e)⟩

theorem good_witness (h : Matches γ R.curve) (p : Nat.Primes) :
    ∃ z, IsFrobenius N p z ∧ Motives.IsFrobenius p (γ z) := by
  have := Zeros.riemann Main.riemann
  have := positive_law h.arithmetic p
  obtain ⟨x, len, v, hv, _⟩ := ((law_length h.arithmetic p).and (gaussian_return h p)).exists
  obtain ⟨z, m, t⟩ := len.mem
  exact ⟨z, isFrobenius_of_stab R len m t, (AlgebraicPrime.isFrobenius_iff p.property).mpr
    ⟨v, hv.1, first_of_realizes hv z m t⟩⟩

/-- Pull back the arithmetic projection without assuming compatibility of
Galois projections, labels, or individual Frobenius lifts. -/
theorem pullback_test (h : Matches γ R.curve) {f : Z' →ₜ* Z}
    (fr : ∀ (Y : Flow) (q : Z.Hom Y), Y.Lie → ∀ᶠ p in cofinite,
      ∀ z z', IsFrobenius N p z → IsFrobenius N' p z' → ∃ g, q (f z') = q (g * z * g⁻¹)) :
    CoversGal N' (γ.comp f) := by
  intro U o
  obtain ⟨Y, q, lie, ker⟩ := exists_lie_hom (γ.continuous.tendsto' 1 1 (map_one γ) o)
  filter_upwards [fr Y q lie] with p k z' m
  obtain ⟨z, n, hz⟩ := good_witness h p
  obtain ⟨g, e⟩ := k z z' n m
  have F : Motives.IsFrobenius p (γ (g * z * g⁻¹)) := by
    rw [map_mul, map_mul, map_inv]
    exact hz.conj (γ g)
  refine ⟨_, F, ?_⟩
  have small := ker ((g * z * g⁻¹)⁻¹ * f z') (by rw [map_mul, map_inv, e, inv_mul_cancel])
  change γ _ ∈ U at small
  rwa [map_mul, map_inv] at small

theorem cover_iff (R : Realisation N D) : CoversGal N γ ↔ Matches γ R.curve := by
  refine ⟨matches_of_cover R, fun h => ?_⟩
  exact pullback_test (N' := N) (f := ContinuousMonoidHom.id Z) h
    fun Y q lie => LanglandsGroupTheory.eventually_conj N q.toContinuousMonoidHom lie

theorem pullback_match (h : Matches γ R.curve) {f : Z' →ₜ* Z} (m : IsMorphism N' N f) :
    CoversGal N' (γ.comp f) :=
  pullback_test h fun _ q lie => m.frobenius q.toContinuousMonoidHom lie


/-- Intrinsic to the cover. Realizations can be chosen independently. -/
theorem cover_projection_iff (k : CoversGal N γ) {ρ : Z →ₜ* GalQ} :
    CoversGal N ρ ↔ ∃! a : GalQ, ∀ z, ρ z * a = a * γ z := by
  obtain ⟨_, _, _, _, ⟨R'⟩⟩ := CoversAreCurves.out N
  exact (cover_iff R').trans (projection_iff (matches_of_cover R' k))

theorem on_morphism [Integers.Large L'] (h : CoversGal N γ) (k : CoversGal N' δ)
    {f : Z' →ₜ* Z} (m : IsMorphism N' N f) :
    ∃! a : GalQ, ∀ z, γ (f z) * a = a * δ z := by
  obtain ⟨_, _, _, _, ⟨R'⟩⟩ := CoversAreCurves.out N
  exact (cover_projection_iff k).mp (pullback_match (matches_of_cover R' h) m)

end ReturnComparison.Gaussian
