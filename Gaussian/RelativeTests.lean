import Gaussian.TransportRule

/-! Both matrix presentations and the containing world may vary with
the finite tests. There is no a priori matrix rule on the second marking. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives.BaseExistence₄ GaussianFoundations.Large
open MeasureTheory GaussianFoundations.Places
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_liesOver ordAt)
open scoped ENNReal
variable {σ : GalQ}

def Testable (A B : Zones L) : Prop :=
  ∀ s : Finset (ℕ → ℤ), (∀ t ∈ s, (integerDiag t).Admissible) →
    ∃ (P : Lin) (_ : World P) (e : Ext L P)
      (M : Mx (zonesMap A e)) (N : Mx (zonesMap B e)), shared M N s

def ZeroCost (A B : Zones L) (σ : GalQ) : Prop :=
  ∀ x : Qbar, x ≠ 0 → Same (A.div (logSize x)) (B.div (logSize (σ x)))

theorem cost_up {P : Lin} [World P] (e : Ext L P) {M : Mx (zonesMap A e)}
    {N : Mx (zonesMap B e)} {x : Qbar} (n : x ≠ 0) :
    distortion M N x (σ x) = 0 ↔ Same (A.div (logSize x)) (B.div (logSize (σ x))) := by
  rw [← Same.div_iff e,Same]
  have t := distortion_abs M N σ n
  change _ ↔ ddeg |difference (zonesMap A e) (zonesMap B e) σ x| = 0
  rw [t,mul_eq_zero,or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]

theorem global_cost (h : Testable A B) : ∃ σ, ZeroCost A B σ := by
  obtain ⟨P,_,e,M,N,_⟩ := h ∅ (by simp)
  have k : SeparateTests M N := by
    intro x n
    obtain ⟨s,l,p⟩ := tests_for n
    obtain ⟨Q,_,d,Y,T,r⟩ := h s l
    obtain ⟨σ,j⟩ := p r
    exact ⟨σ,(cost_up e n).mpr ((cost_up d n).mp j)⟩
  obtain ⟨σ,b⟩ := simultaneous_height.mp k
  exact ⟨σ,fun x n => (cost_up e n).mp (b x n)⟩

end ScalarActions
end ReturnComparison.Gaussian
