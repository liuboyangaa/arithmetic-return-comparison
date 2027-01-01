import Gaussian.RankOneTwists
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.UniformiserValue
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Kummer
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.WreathProductKernel

/-! Kummer theory in the original library supplies a twist changing
the sign at one sheet and nowhere else, at arbitrarily small scale. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Twisted
variable {Z Γ : Type} [Group Z] [TopologicalSpace Z]
    [Group Γ] [TopologicalSpace Γ] {H : Subgroup Z} {V : Subgroup Γ}
    {f g : Z → ℂ} {x y : Z}

variable {B : Subgroup GQ}

theorem Line.conj (a : Line H f) (m : x ∈ H) (n : y ∈ H) :
    f (y⁻¹ * x * y) = f x := by
  rw [a.mul (H.mul_mem (H.inv_mem n) m) n,a.mul (H.inv_mem n) m,
    mul_comm _ (f x),mul_assoc,← a.mul (H.inv_mem n) n,inv_mul_cancel,a.unit,mul_one]

theorem small (o : IsOpen (B : Set GQ)) {W : Set GQ} (n : W ∈ 𝓝 1) :
    ∃ (ψ : GQ → ℂ) (τ : GQ), Line B ψ ∧ τ ∈ W ∧
      ∀ d, d⁻¹ * τ * d ∈ B ∧ ψ (d⁻¹ * τ * d) = if d ∈ B then -1 else 1 := by
  obtain ⟨E,k⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
    (inter_mem n (o.mem_nhds B.one_mem))
  let N := E.toIntermediateField.fixingSubgroup
  have u : IsOpenNormal N := ⟨inferInstance,E.toIntermediateField.fixingSubgroup_isOpen⟩
  have l : N ≤ B := fun _ m => (k m).2
  obtain ⟨ψ,t,v,τ,r,b,w⟩ := GenericP.char (Γ := {G := GQ}) (s_kummer s_value) N B u l
  have a : Line B ψ := ⟨t,v⟩
  refine ⟨ψ,τ,a,(k r).1,fun d => ⟨l (u.1.conj_mem' _ r d),?_⟩⟩
  split_ifs with h
  · exact (a.conj (l r) h).trans b
  · exact w _ h

end Twisted
end ReturnComparison.Gaussian
