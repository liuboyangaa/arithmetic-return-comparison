import Gaussian.IdeleCross

/-! Vanishing of degree-one cohomology for cyclic extensions. -/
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


open scoped Classical

theorem cyclic_vanish [IsGalois E F] (h : W.IsWeil) [IsCyclic Gal(F/E)] :
    Vanish E F := by
  intro b a
  obtain ⟨τ,g⟩ := IsCyclic.exists_monoid_generator (α := Gal(F/E))
  have n : ∏ σ : Gal(F/E), inc (σ : F →+* F) (b τ) = 1 := by
    have m := Equiv.prod_comp (Equiv.mulRight τ) b
    change (∏ σ, b (σ*τ)) = _ at m
    simp only [a _ τ,Finset.prod_mul_distrib,mul_eq_left] at m
    exact m
  obtain ⟨x,e⟩ := cyclic_norm h g n
  have d := correct_cross a x
  have r : correct b x τ = 1 := by
    unfold correct go
    rw [e,div_self']
  apply principal_correct (c := x)
  refine ⟨1,fun σ => ?_⟩
  obtain ⟨k,rfl⟩ := g σ
  change correct b x (τ ^ k) = _
  rw [map_one,div_one]
  induction k with
  | zero => rw [pow_zero,cross_one d]
  | succ k ih => rw [pow_succ,d _ _,ih,r,map_one,mul_one]

end WeilDescent
end ReturnComparison.Gaussian
