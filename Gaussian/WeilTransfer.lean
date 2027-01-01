import Gaussian.WeilPlaces

/-! The norm and conjugation conventions are derived from the
transfer property of the original Weil candidate. -/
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

open scoped Classical

theorem transfer_fibre (h : W.IsWeil) (f : E →+* F) (a : u ∈ W.sub i)
    (y : (F →+* Qbar) → W.W) (r : ∀ j, W.act (y j) i = j) :
    inc f (W.artin (i.comp f) u) =
      ∏ j with j.comp f = i.comp f, W.artin i ((y (W.act u j))⁻¹ * u * y j) := by
  obtain ⟨x,m⟩ := QuotientGroup.mk_surjective (W.artin (i.comp f) u)
  rw [← m,inc_mk]
  exact h.transfer _ _ f _ i y (induced f) r u (sub_comp f a) x m.symm

theorem transfer_auto (h : W.IsWeil) (f : F →+* F) (l : Surjective f)
    (a : u ∈ W.sub i) :
    inc f (W.artin (i.comp f) u) = W.artin i u := by
  choose y r using transitive h i
  have k : (Finset.univ.filter fun j : F →+* Qbar => j.comp f = i.comp f) = {i} := by
    ext j
    simp [RingHom.cancel_right (f := f) l]
  have b := inv_mem (sub_act.mpr (r i))
  rw [transfer_fibre h f a y r,k,Finset.prod_singleton,sub_act.mp a]
  simpa only [inv_inv] using transported h _ a b

theorem coordinate_change (h : W.IsWeil) (f : F →+* F) (l : Surjective f)
    (g : W.act w i = i.comp f) (a : u ∈ W.sub i) :
    W.artin i (w * u * w⁻¹) = inc f (W.artin i u) := by
  have t : W.act (w*u*w⁻¹) (i.comp f) = i.comp f := by
    rw [← g,← act_mul,mul_assoc,inv_mul_cancel,mul_one,act_mul,sub_act.mp a]
  have b : w*u*w⁻¹ ∈ W.sub i := by
    apply sub_act.mpr
    apply (RingHom.cancel_right (f := f) l).mp
    exact t
  have c := (h.abelian F i).move w u a
  rw [g] at c
  rw [← transfer_auto h f l b,c]

end WeilDescent
end ReturnComparison.Gaussian
