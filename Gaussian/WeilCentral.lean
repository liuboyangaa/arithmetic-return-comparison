import Gaussian.LargeDegrees

/-! The class of a central Galois-neutral element at a normal
number field descends to a rational idèle class. -/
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

open GaussianFoundations.Motives.Fields Module
open scoped Classical

def Central (W : Candidate) (u : W.W) : Prop := ∀ y, y * u = u * y

omit [NumberField F] in
theorem neutral_sub (g : W.gal u = 1) (i : F →+* Qbar) : u ∈ W.sub i :=
  sub_iff.mpr fun _ => by rw [g];rfl

theorem central_fixed (h : W.IsWeil) (g : W.gal u = 1) (c : Central W u)
    (i : F →+* Qbar) (s : F →+* F) (r : Surjective s) :
    inc s (W.artin i u) = W.artin i u := by
  obtain ⟨w,a⟩ := transitive h i (i.comp s)
  rw [← coordinate_change h _ r a (neutral_sub g i),c w,mul_inv_cancel_right]

theorem central_norm [Algebra E F] [IsGalois E F] (h : W.IsWeil) (g : W.gal u = 1)
    (c : Central W u) (i : F →+* Qbar) :
    inc (algebraMap E F) (W.artin (i.comp (algebraMap E F)) u) =
      W.artin i u ^ finrank E F := by
  rw [galois_product h (neutral_sub g i)]
  have r (σ : Gal(F/E)) := central_fixed h g c i σ.toRingEquiv.toRingHom σ.surjective
  simp only [r,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

end WeilDescent
end ReturnComparison.Gaussian
