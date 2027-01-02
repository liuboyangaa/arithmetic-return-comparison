import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Limits

/-! Complements of subobjects give actual direct sums before applying
any comparison functor. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Direct
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {E : C}
  {X Y Z : Subobject E}

theorem joint (h : X ⊔ Y = ⊤) {A : C} (g : E ⟶ A)
    (p : X.arrow ≫ g = 0) (q : Y.arrow ≫ g = 0) : g = 0 := by
  have t : (⊤ : Subobject E) ≤ kernelSubobject g :=
    h ▸ sup_le (le_kernelSubobject g X p) (le_kernelSubobject g Y q)
  have r := kernelSubobject_arrow_comp g
  rw [top_le_iff.mp t] at r
  exact (cancel_epi (⊤ : Subobject E).arrow).mp (r.trans comp_zero.symm)

theorem iso (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤) :
    IsIso (biprod.desc X.arrow Y.arrow) := by
  have : Epi (biprod.desc X.arrow Y.arrow) := by
    apply epi_of_cancel_zero
    intro A g h
    apply joint q g
    · simpa using congrArg (fun k => biprod.inl ≫ k) h
    · simpa using congrArg (fun k => biprod.inr ≫ k) h
  have : Mono (biprod.desc X.arrow Y.arrow) := by
    apply mono_of_cancel_zero
    intro A g h
    have t := biprod.total (X := (X : C)) (Y := (Y : C))
    have e : g ≫ biprod.fst ≫ X.arrow = -(g ≫ biprod.snd ≫ Y.arrow) := by
      rw [← add_eq_zero_iff_eq_neg]
      simpa only [add_comp,comp_add,Category.assoc,biprod.inl_desc,biprod.inr_desc] using
        (show g ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          biprod.desc X.arrow Y.arrow = 0 by rw [t,Category.id_comp,h])
    have a : (X ⊓ Y).Factors (g ≫ biprod.fst ≫ X.arrow) := by
      rw [Subobject.inf_factors]
      constructor
      · rw [← Category.assoc];exact Subobject.factors_comp_arrow _
      · rw [e,← Category.assoc,← neg_comp];exact Subobject.factors_comp_arrow _
    rw [p,Subobject.bot_factors_iff_zero] at a
    have b := neg_eq_zero.mp (e.symm.trans a)
    rw [← Category.assoc] at a b
    ext
    · rw [a,zero_comp,zero_comp]
    · rw [b,zero_comp,zero_comp]
  exact isIso_of_mono_of_epi _

end Direct
end ReturnComparison.Gaussian
