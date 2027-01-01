import Gaussian.ExpansionTest

/-! Graph tests detect a change of the selected algebraic place.
The tests allow a single global change of algebraic closure. -/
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


def Aligned (M : Mx A) (N : Mx B) (a : GalQ) : Prop :=
  ∀ x : Qbar, x ≠ 0 → distortion M N x (a x) = 0

theorem nonneg (M : Mx A) (N : Mx B) {x y : Qbar} (n : x ≠ 0) (k : y ≠ 0) :
    0 ≤ distortion M N x y := by
  rw [distortion_eq M N n k]
  exact divisor_degree_nonneg le_sup_right

variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
  {M : Mx A} {N : Mx B} {a : GalQ}

theorem aligned_selects (e : Aligned M N a) (i : A.Selects w u) (j : B.Selects w v) :
    a • u = v := by
  suffices u = a⁻¹ • v by rw [this,smul_inv_smul]
  apply eq_of_expansion
  intro x n h
  have k := (map_ne_zero_iff a a.injective).mpr n
  have z := e x n
  rw [distortion_eq M N n k] at z
  have r := (expands j k).mp (((expands i n).mpr h).trans_le (invisible_change z w))
  exact r

theorem detects_change (M : Mx A) (N : Mx B) (a : GalQ)
    (i : A.Selects w u) (j : B.Selects w v) (h : a • u ≠ v) :
    ∃ x : Qbar, x ≠ 0 ∧ 0 < distortion M N x (a x) := by
  by_contra! e
  exact h (aligned_selects (M := M) (N := N)
    (fun x n => (e x n).antisymm (nonneg M N n ((map_ne_zero_iff a a.injective).mpr n))) i j)

end Scalars
end ReturnComparison.Gaussian
