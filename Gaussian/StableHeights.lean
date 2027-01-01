import Gaussian.ScalarProjection

/-! Exact return stability transports across the matrix comparison
at every rational prime. Failure forces strictly positive distortion
against every globally conjugated choice of a reference model. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}
variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {c : GaussianFoundations.Curve L Z}
open GaussianFoundations.Integers (placesOver)

theorem aligned_stable (e : Aligned M N a) (h : Tied A c γ) (k : Tied B c δ)
    (p : Nat.Primes) : Stable γ c A p ↔ Stable δ c B p := by
  have d (z) : δ z = a * γ z * a⁻¹ := eq_mul_inv_iff_mul_eq.mpr (aligned_projection e h k z)
  unfold Stable
  rw [aligned_measure e p]
  have t := ae_mark A p
  rw [aligned_measure e p] at t
  constructor
  · intro s
    filter_upwards [s,t] with y g j v l z m n
    have r := (j _).mpr rfl
    rw [d,← aligned_selects e r l]
    exact (g _ r z m n).conj a
  · intro s
    filter_upwards [s,ae_mark B p] with y g j u l z m n
    have r := (j _).mpr rfl
    have i := (g _ r z m n).conj a⁻¹
    rw [← aligned_selects e l r,inv_smul_smul,d] at i
    simpa [mul_assoc] using i

theorem base_aligned {C : AbelianMotives.Base} {Y : Zones C.L} {P : Mx Y}
    (h : ExactBase C) (k : Tied Y C.R.curve C.E.galois) (e : Aligned C.mx P a) :
    a = 1 ∧ ∀ p : Nat.Primes, Y.primes.ord p =ᵐ[volume] C.R.curve.ord p ∧
      Stable C.E.galois C.R.curve Y p :=
  ⟨aligned_identity e C.tied k, fun p =>
    ⟨(aligned_order e p).symm.trans (h p).1,(aligned_stable e C.tied k p).mp (h p).2⟩⟩

theorem instability_cost (M : Mx A) (N : Mx B) (h : Tied A c γ) (k : Tied B c δ)
    (p : Nat.Primes) (s : Stable γ c A p) (t : ¬ Stable δ c B p) (a : GalQ) :
    ∃ x : Qbar, x ≠ 0 ∧ 0 < distortion M N x (a x) := by
  by_contra! f
  have e : Aligned M N a :=
    fun x n => (f x n).antisymm (nonneg M N n ((map_ne_zero_iff a a.injective).mpr n))
  exact t ((aligned_stable e h k p).mp s)

end Scalars
end ReturnComparison.Gaussian
