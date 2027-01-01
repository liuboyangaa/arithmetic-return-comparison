import Gaussian.CyclicNorm

/-! Crossed homomorphisms with the concrete extension-of-idèles action. -/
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

variable [Algebra E F]


def go (σ : Gal(F/E)) := inc (σ : F →+* F)

omit [NumberField E] in
theorem go_mul (σ τ : Gal(F/E)) (c : Class F) :
    go (σ*τ) c = go σ (go τ c) :=
  inc_comp (τ : F →+* F) (σ : F →+* F) _

omit [NumberField E] in
theorem go_one (c : Class F) : go (1 : Gal(F/E)) c = c := inc_id _

def Cross (b : Gal(F/E) → Class F) : Prop := ∀ σ τ, b (σ*τ) = b σ * go σ (b τ)

def Principal (b : Gal(F/E) → Class F) : Prop := ∃ c, ∀ σ, b σ = c / go σ c

def Vanish (E F : Type) [Field E] [Field F] [NumberField F] [Algebra E F] : Prop :=
  ∀ (b : Gal(F/E) → Class F), Cross b → Principal b

variable {b : Gal(F/E) → Class F}

omit [NumberField E] in
theorem cross_one (h : Cross b) : b 1 = 1 := by
  simpa only [one_mul,go_one,mul_eq_left] using (h 1 1).symm

def correct (b : Gal(F/E) → Class F) (c : Class F) (σ : Gal(F/E)) :=
  b σ / (c / go σ c)

omit [NumberField E] in
theorem correct_cross (h : Cross b) (c : Class F) : Cross (correct b c) := by
  intro σ τ
  simp only [correct,h σ τ,go_mul,map_div]
  rw [div_mul_div_comm,div_mul_div_cancel]

omit [NumberField E] in
theorem principal_correct {c : Class F} (h : Principal (correct b c)) : Principal b := by
  obtain ⟨y,d⟩ := h
  refine ⟨y*c,fun σ => ?_⟩
  rw [map_mul,mul_div_mul_comm,← d]
  exact (div_mul_cancel ..).symm

end WeilDescent
end ReturnComparison.Gaussian
