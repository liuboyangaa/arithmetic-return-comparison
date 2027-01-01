import Gaussian.AdeleTrace

/-! Descent first on idèles. The normalized trace also recognizes
principal idèles in the image, giving injectivity on classes. -/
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

theorem adele_inj : Injective (adeleMap₃ (algebraMap E F)) := by
  obtain ⟨_,h,-⟩ := normalized_trace E F
  exact h.injective

theorem idele_descend [IsGalois E F] {x : Idele F}
    (k : ∀ σ : Gal(F/E), push (σ : F →+* F) x = x) :
    ∃ y : Idele E, push (algebraMap E F) y = x := by
  obtain ⟨t,-,-,r⟩ := normalized_trace E F
  have a := r ‹_› x.val fun σ => congrArg Units.val (k σ)
  have b := r ‹_› (x⁻¹).val fun σ =>
    congrArg Units.val ((map_inv (push (σ : F →+* F)) x).trans (congrArg Inv.inv (k σ)))
  have m : t x.val * t (x⁻¹).val = 1 := by
    apply adele_inj (F := F)
    rw [map_mul,a,b,map_one]
    exact x.val_inv
  exact ⟨⟨_,_,m,(mul_comm ..).trans m⟩,Units.ext a⟩

theorem inc_inj : Injective (inc (algebraMap E F)) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro c h
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective c
  rw [inc_mk] at h
  obtain ⟨a,j⟩ := (QuotientGroup.eq_one_iff _).mp h
  have g : algebraMap F (Adele F) (a : F) = adeleMap₃ (algebraMap E F) u.val :=
    congrArg Units.val j
  obtain ⟨t,l,r,-⟩ := normalized_trace E F
  obtain ⟨b,e⟩ := r a
  rw [g,l _] at e
  have n : b ≠ 0 := by
    rintro rfl
    have := (AdeleRing.algebraMap_injective (𝓞 E) E).nontrivial
    exact u.ne_zero (e.trans (map_zero _))
  exact (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 b n,Units.ext e.symm⟩

end WeilDescent
end ReturnComparison.Gaussian
