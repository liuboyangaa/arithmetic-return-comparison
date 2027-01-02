import Gaussian.IntegralSpectrum
import Gaussian.StableHeights
import Gaussian.AbsoluteSeparation

/-! Every finite family may be tested in a different extension, with
a different nonzero map. There is no compatibility assumption on the maps. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives AbelianMotives.BaseExistence₄
open MeasureTheory

def Overlap (M : Mx A) (N : Mx B) : Prop :=
  ∀ s : Finset (ℕ → ℤ), (∀ t ∈ s, (integerDiag t).Admissible) →
    ∃ (P : Lin) (_ : World P) (e : Ext L P),
      shared (matrixRuleMap M e) (matrixRuleMap N e) s

theorem align {M : Mx A} {N : Mx B} (h : Overlap M N) :
    ∃ σ : GalQ, Aligned M N σ := by
  apply simultaneous_height.mp
  intro x n
  obtain ⟨s,p,q⟩ := tests_for n
  obtain ⟨P,_,e,t⟩ := h s p
  obtain ⟨σ,k⟩ := q t
  refine ⟨σ,?_⟩
  have v := distortion_abs (matrixRuleMap M e) (matrixRuleMap N e) σ n
  rw [k,mul_zero] at v
  have j : difference (zonesMap A e) (zonesMap B e) σ x = e.div (difference A B σ x) :=
    (map_sub e.div _ _).symm
  have eq (w : L.Div) : ddeg |e.div w| = ddeg |w| := by
    rw [← e.divisorDegree_div |w|,abs,abs,e.div_sup,map_neg]
  rwa [j,eq,distortion_abs M N σ n,mul_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0)] at v

variable [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z}
    {γ δ : Z →ₜ* GalQ} {M : Mx A} {N : Mx B}

theorem match_tied (h : Overlap M N) (i : Tied A c γ) (j : Tied B c δ) :
    ∃ σ : GalQ, SameReadings A B σ ∧ (∀ z, δ z * σ = σ * γ z) ∧
      ∀ p, Stable γ c A p ↔ Stable δ c B p := by
  obtain ⟨σ,t⟩ := align h
  exact ⟨σ,aligned_readings t,aligned_projection t i j,aligned_stable t i j⟩

theorem exact_transfer {C : Base} (d : ExactBase C) {Y : Zones C.L} {T : Mx Y}
    (h : Overlap C.mx T) (j : Tied Y C.R.curve C.E.galois) :
    SameReadings C.zones Y 1 ∧ ∀ p : Nat.Primes, Y.primes.ord p =ᵐ[volume] C.R.curve.ord p ∧
        Stable C.E.galois C.R.curve Y p := by
  obtain ⟨σ,t⟩ := align h
  obtain ⟨rfl,q⟩ := base_aligned d j t
  exact ⟨aligned_readings t,q⟩

end ScalarActions
end ReturnComparison.Gaussian
