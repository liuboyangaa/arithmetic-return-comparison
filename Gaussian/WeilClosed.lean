import Gaussian.WeilBand

/-! Closed comparison tests descend to every subfield. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}

variable {Z : Type} [Group Z] {α β : Z →* W.W}

theorem closed_test (h : W.IsWeil) (i : F →+* Qbar) (α β : Z →* W.W) :
    IsClosed {u | Solves α β i u} := by
  let N := (⁅W.sub i,W.sub i⁆ : Subgroup W.W).topologicalClosure
  have e : {u | Solves α β i u} = (W.sub i : Set W.W) ∩
      ⋂ z, {u | β z * (u * α z * u⁻¹)⁻¹ ∈ N} := by
    ext x
    simp only [Set.mem_ofPred_eq,SetLike.mem_coe,Solves,Set.mem_inter_iff,Set.mem_iInter,(h.abelian _ i).ker,N]
  rw [e]
  exact (sub_closed W i).inter (isClosed_iInter fun z =>
    (show IsClosed (N : Set W.W) from isClosed_closure).preimage
      (show Continuous fun u => β z * (u * α z * u⁻¹)⁻¹ by fun_prop))

theorem solves_down (h : W.IsWeil) (m : Solves α β i u) (f : E →+* F) :
    Solves α β (i.comp f) u := by
  have l := sub_comp (W := W) (i := i) f
  refine ⟨l m.1,fun z => ((h.abelian _ _).ker _).mpr ?_⟩
  exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono l l)
    (((h.abelian _ i).ker _).mp (m.2 z))

end WeilDescent
end ReturnComparison.Gaussian
