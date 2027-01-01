import Gaussian.IdeleDiagonal

/-! A continuous left inverse on the whole adèle ring, with a
right inverse exactly on Galois-fixed adèles. -/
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

open Module
variable (E F) [Algebra E F]

theorem normalized_trace :
    ∃ t : Adele F → Adele E, LeftInverse t (adeleMap₃ (algebraMap E F)) ∧
      (∀ u : F, ∃ v : E, t (algebraMap F _ u) = algebraMap E _ v) ∧
      (IsGalois E F → ∀ x, (∀ σ : Gal(F/E), adeleMap₃ (σ : F →+* F) x = x) →
        adeleMap₃ (algebraMap E F) (t x) = x) := by
  let : Module.Finite E F := Module.Finite.of_restrictScalars_finite ℚ E F
  let n := finrank E F
  have p : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have q : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  let ℓ := (n : E)⁻¹ • Algebra.trace E F
  obtain ⟨t,c,g⟩ := SteinbergRankThree.exists_adeleLinear (ℓ.restrictScalars ℚ)
  have b (x y) : t (both F (x,y)) = both E (ℓ x,ℓ y) := g (x,y)
  refine ⟨t,?_,fun u => ⟨ℓ u,by rw [← both_self,b,both_self]⟩,?_⟩
  · have k (x : E) : ℓ (algebraMap E F x) = x := by
      simp [ℓ,Algebra.trace_algebraMap,show (finrank E F : E) ≠ 0 from p,n]
    exact ext_both (f := fun x => t (adeleMap₃ (algebraMap E F) x)) (g := id)
      (by intro u v; rw [adeleMap_both₂,b,k,k];rfl)
      (c.comp (continuous_adeleMap₄ _)) continuous_id
  intro h x j
  have k (u : F) : algebraMap E F (ℓ u) * (n : F) = ∑ σ : Gal(F/E), σ u := by
    simp only [ℓ,LinearMap.smul_apply,smul_eq_mul,map_mul,map_inv₀,map_natCast,
      trace_eq_sum_automorphisms]
    field_simp
  have r : adeleMap₃ (algebraMap E F) (t x) * algebraMap F _ (n : F) =
      ∑ σ : Gal(F/E), adeleMap₃ (σ : F →+* F) x := by
    refine ext_both (f := fun y => adeleMap₃ (algebraMap E F) (t y) *
      algebraMap F _ (n : F)) (g := fun y => ∑ σ : Gal(F/E),
        adeleMap₃ (σ : F →+* F) y) ?_ ?_ ?_ x
    · intro u v
      simp only [b,adeleMap_both₂,← both_self,← map_mul,← map_sum]
      congr 1
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,k]
    · exact ((continuous_adeleMap₄ _).comp c).mul continuous_const
    · exact continuous_finsetSum _ fun _ _ => continuous_adeleMap₄ _
  simp only [j,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,nsmul_eq_mul] at r
  have u : IsUnit (algebraMap F (Adele F) (n : F)) := (isUnit_iff_ne_zero.mpr q).map _
  apply u.mul_left_inj.mp
  rw [r,map_natCast,mul_comm x]

end WeilDescent
end ReturnComparison.Gaussian
