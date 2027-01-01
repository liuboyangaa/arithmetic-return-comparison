import Gaussian.WeilRestrict

/-! No surjectivity condition on the source group is needed. -/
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
variable [IsGalois ℚ F]

theorem principal_on (h : W.IsWeil) (H : Subgroup Gal(F/ℚ)) (c : H → Class F)
    (r : ∀ σ τ, c (σ*τ) = c σ * go (σ : Gal(F/ℚ)) (c τ)) :
    ∃ x, ∀ σ, c σ = x / go (σ : Gal(F/ℚ)) x := by
  let e := IntermediateField.subgroupEquivAlgEquiv H
  let d := fun σ => c (e.symm σ)
  have a : Cross d := by
    intro σ τ
    unfold d
    rw [map_mul,r]
    rfl
  obtain ⟨x,b⟩ := vanish h d a
  refine ⟨x,fun σ => ?_⟩
  have m := b (e σ)
  unfold d at m
  rw [e.symm_apply_apply] at m
  exact m

theorem principal_through (h : W.IsWeil) (ρ : Z →* Gal(F/ℚ)) (b : Z → Class F)
    (m : ∀ x y, b (x*y) = b x * go (ρ x) (b y))
    (k : ∀ x, ρ x = 1 → b x = 1) : ∃ c, ∀ x, b x = c / go (ρ x) c := by
  choose s e using ρ.rangeRestrict_surjective
  let d := fun σ => b (s σ)
  have f (x : Z) : d (ρ.rangeRestrict x) = b x := by
    let y := s (ρ.rangeRestrict x)
    have t : ρ y = ρ x := congrArg Subtype.val (e _)
    have r := m x (x⁻¹*y)
    rw [mul_inv_cancel_left,k (x⁻¹*y) (by rw [map_mul,map_inv,t,inv_mul_cancel]),map_one,mul_one] at r
    exact r
  have a : ∀ σ τ, d (σ*τ) = d σ * go (σ : Gal(F/ℚ)) (d τ) := by
    intro σ τ
    obtain ⟨x,rfl⟩ := ρ.rangeRestrict_surjective σ
    obtain ⟨y,rfl⟩ := ρ.rangeRestrict_surjective τ
    rw [← map_mul,f,f,f]
    exact m x y
  obtain ⟨c,r⟩ := principal_on h _ _ a
  exact ⟨c,fun x => (f x).symm.trans (r _)⟩

end WeilDescent
end ReturnComparison.Gaussian
