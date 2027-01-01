import Gaussian.WeilNorm

/-! The image of a single cyclic coboundary is compact. -/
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


variable [Algebra E F]
def boundary (τ : Gal(F/E)) : Class F →* Class F :=
  MonoidHom.mk' (fun x => x / inc (τ : F →+* F) x) fun x y => by
    rw [map_mul,mul_div_mul_comm]
omit [NumberField E] in
theorem boundary_apply (τ : Gal(F/E)) (x : Class F) :
    boundary τ x = x / inc (τ : F →+* F) x := rfl
omit [NumberField E] in
theorem boundary_compact (τ : Gal(F/E)) :
    IsCompact (boundary τ).range.carrier := by
  have eq : (boundary τ).range.carrier =
      boundary τ '' {x : Class F | pos x = 0} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨y / real F (pos y),by simp,?_⟩
      rw [map_div,boundary_apply τ (real F _),real_fixed,div_self',div_one]
    · rintro ⟨y,_,rfl⟩
      exact ⟨y,rfl⟩
  rw [eq]
  exact isCompact_ker.image (continuous_id.div' (inc (τ : F →+* F)).continuous)
omit [NumberField E] in
theorem boundary_closed (τ : Gal(F/E)) :
    IsClosed ((boundary τ).range : Set (Class F)) := by
  let : T2Space (Class F) := GaussianFoundations.Ideles.instFacts.1
  exact (boundary_compact τ).isClosed

end WeilDescent
end ReturnComparison.Gaussian
