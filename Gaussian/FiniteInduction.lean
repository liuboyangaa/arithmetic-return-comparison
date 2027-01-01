import Gaussian.DetectFunction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.CharacterOperations

/-! Finite-index induction in a possibly noncompact group. We use the
original extension-by-zero and convolution lemmas, requiring finite
index directly so the real time line can be retained. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Twisted
variable {Z Γ : Type} [Group Z] [TopologicalSpace Z]
    [Group Γ] [TopologicalSpace Γ] {H : Subgroup Z} {V : Subgroup Γ}
    {f g : Z → ℂ} {x y : Z}
variable {B : Subgroup GQ} {γ : Z →ₜ* GQ}
variable [Fintype (Z ⧸ H)]
open Matrix GeneralLinearForms.Unique.OpsP GeneralLinearForms.Unique.CharP
open ModelCorollaries.Statement (Rep)

variable {n : ℕ}

def inducedMatrix (ρ : Rep H n) :
    Z →* Matrix (Z ⧸ H) (Z ⧸ H) (Matrix (Fin n) (Fin n) ℂ) where
  toFun z := .of fun i j => ex ρ (i.out⁻¹ * z * j.out)
  map_one' := by
    ext i j : 1
    rw [of_apply,mul_one]
    by_cases w : i = j
    · subst j
      rw [one_apply_eq,inv_mul_cancel,ex_of _ H.one_mem]
      exact congrArg Subtype.val (map_one ρ)
    · have l : i.out⁻¹ * j.out ∉ H := by
        intro m
        have b : QuotientGroup.mk i.out = (QuotientGroup.mk j.out : Z ⧸ H) :=
          QuotientGroup.eq.mpr m
        exact w (i.out_eq.symm.trans (b.trans j.out_eq))
      rw [one_apply_ne w,ex_of_not _ l]
  map_mul' x y := by
    ext i j : 1
    simp only [mul_apply,of_apply]
    simpa only [mul_assoc] using (sum_ex ρ (x := i.out⁻¹ * x) (y := y * j.out)).symm

def matrixRep (ρ : Rep H n) :
    Z →* Matrix ((Z ⧸ H) × Fin n) ((Z ⧸ H) × Fin n) ℂ :=
  (compRingEquiv _ _ ℂ).toMonoidHom.comp (inducedMatrix ρ)

theorem finite_induction [IsTopologicalGroup Z] (o : IsOpen (H : Set Z))
    (h : IsCharacterOn₂ H f) : IsUnitaryRepCharacter (ind H f) := by
  obtain ⟨n,ρ,w⟩ := h
  have c : Continuous (matrixRep ρ) := by
    refine continuous_matrix fun i j => ?_
    exact ((continuous_ex ρ o).comp (show Continuous (fun z => i.1.out⁻¹ * z * j.1.out)
      by fun_prop)).matrix_elem i.2 j.2
  have t : ∀ z, star (matrixRep ρ z) = matrixRep ρ z⁻¹ := by
    intro z
    ext i j
    change (ex ρ (j.1.out⁻¹ * z * i.1.out))ᴴ i.2 j.2 = ex ρ (i.1.out⁻¹ * z⁻¹ * j.1.out) i.2 j.2
    rw [← ex_inv];simp [mul_assoc]
  have e : ind H f = (fun z => (matrixRep ρ z).trace) := by
    funext z
    rw [ind,finsum_eq_sum_of_fintype,trace,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (ex ρ (i.out⁻¹ * z * i.out)).trace
    split_ifs with l
    · rw [ex_of ρ l]; exact (congrFun w ⟨_,l⟩).symm
    · rw [ex_of_not ρ l,trace_zero]
  exact e.symm ▸ isUnitaryCharacter_trace _ c t

end Twisted
end ReturnComparison.Gaussian
