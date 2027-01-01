import Gaussian.Ambiguity

/-! An obstruction which quantifies over every projection passing Matches.
The reference mark must be exact only on the set of primes being tested. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory
open GaussianFoundations
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives.Conductors (Matches)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
  {A : Zones L} {c : GaussianFoundations.Curve L Z} {γ δ : Z →ₜ* GalQ}
  {p : Nat.Primes} {b : GalQ}

def projectBy (b : GalQ) (γ : Z →ₜ* GalQ) : Z →ₜ* GalQ where
  toFun z := b * γ z * b⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul]; group
  continuous_toFun := (continuous_const.mul γ.continuous).mul continuous_const

theorem projectBy_mul (b : GalQ) (γ : Z →ₜ* GalQ) (z : Z) :
    projectBy b γ z * b = b * γ z := mul_inv_cancel_right _ _

theorem stable_profile (h : Matches γ c) (same : A.primes.ord p =ᵐ[volume] c.ord p)
    (ok : Stable γ c A p) (a : ℕ → GalQ) (eq : ∀ z, δ z * b = b * γ z) :
    Stable δ c (relabelZones a A) p ↔ a p = b := by
  have k := conjugate_matches h eq
  have m := (zone_criterion h A p same).mp ok
  rw [zone_criterion k _ p (by rw [relabel_primes]; exact same)]
  have n := gaussian_return k p
  rw [← law_eq same] at m n ⊢
  constructor
  · intro other
    by_contra neq
    refine no_fixed_marks A p (show (a p)⁻¹ * b ≠ 1 from mt inv_mul_eq_one.mp neq) ?_
    filter_upwards [m, other, relabel_mark a A p] with x u v e
    rw [mul_smul, place_alignment eq u v, e, inv_smul_smul]
  · intro e
    filter_upwards [m, n, relabel_mark a A p] with x u v f
    obtain ⟨w, hw, _⟩ := v
    rw [f, e, place_alignment eq u hw]
    exact hw

/-- On an arbitrary family, even an infinite one, the local choices can be
realized simultaneously exactly when all their conjugators are the same. -/
theorem simultaneous_marks (h : Matches γ c) (P : Set Nat.Primes)
    (exactP : ∀ p ∈ P, A.primes.ord p =ᵐ[volume] c.ord p ∧ Stable γ c A p)
    (a : ℕ → GalQ) :
    (∃ δ : Z →ₜ* GalQ, Matches δ c ∧ ∀ p ∈ P, Stable δ c (relabelZones a A) p) ↔
      ∃ b : GalQ, ∀ p ∈ P, a p = b := by
  constructor
  · rintro ⟨δ, k, m⟩
    obtain ⟨b, eq, _⟩ := projection_unique h k
    exact ⟨b, fun p hp => (stable_profile h (exactP p hp).1 (exactP p hp).2 a eq).mp (m p hp)⟩
  · rintro ⟨b, m⟩
    have eq := projectBy_mul b γ
    exact ⟨_, conjugate_matches h eq, fun p hp =>
      (stable_profile h (exactP p hp).1 (exactP p hp).2 a eq).mpr (m p hp)⟩

end ReturnComparison.Gaussian
