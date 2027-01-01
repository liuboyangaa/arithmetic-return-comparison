import Gaussian.Distortion

/-! Evaluate a scalar expansion at a selected place. This uses
the original Selects predicate on nonnegative simple functions. -/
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

theorem simple_pos {φ : AlgebraicPrime → ℝ} (s : AlgebraicPrime.Simple φ) :
    AlgebraicPrime.Simple (φ ⊔ 0) := by
  obtain ⟨S,h⟩ := s.supp
  refine ⟨s.loc.map (fun t => max t 0),S,fun v l => ?_⟩
  simp [h v l]

theorem div_pos (A : Zones L) {φ : AlgebraicPrime → ℝ} (s : AlgebraicPrime.Simple φ) :
    A.div (φ ⊔ 0) = A.div φ ⊔ 0 := by
  have z : AlgebraicPrime.Simple (0 : AlgebraicPrime → ℝ) :=
    ⟨AlgebraicPrime.locConst_const 0,∅,fun _ _ => rfl⟩
  have c : AlgebraicPrime.Simple (φ ⊓ 0) := by
    obtain ⟨S,h⟩ := s.supp
    refine ⟨s.loc.map (fun t => min t 0),S,fun v l => ?_⟩
    simp [h v l]
  have e : φ ⊔ 0 = φ - (φ ⊓ 0) := by
    rw [sub_inf,sub_self,sub_zero,sup_comm]
  rw [e,A.div_sub s c,A.div_inf s z,A.div_zero,sub_inf,sub_self,sub_zero,sup_comm]

variable [Sheaves L] [Places L] {w : L.Place} {u : AlgebraicPrime}

theorem expands (a : A.Selects w u) {x : Qbar} (n : x ≠ 0) :
    0 < ordAt (A.div (logSize x) ⊔ 0) w ↔ 1 < u.abs x := by
  obtain ⟨t,p,h⟩ := a
  rw [← div_pos A (log_simple n),
    (h _ (simple_pos (log_simple n)) le_sup_right).ordAt,ENNReal.ofReal_pos,
    mul_pos_iff_of_pos_right p]
  change 0 < max (Real.log (u.abs x)) 0 ↔ _
  simp [Real.log_pos_iff (u.abs.pos n).le]

end Scalars
end ReturnComparison.Gaussian
