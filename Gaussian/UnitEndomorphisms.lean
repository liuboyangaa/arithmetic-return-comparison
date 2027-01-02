import Gaussian.CommutingImage
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

noncomputable section
namespace ReturnComparison.Gaussian
namespace Direct
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {E : C}
  {X Y Z : Subobject E}
variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
open CategoryTheory.MonoidalCategory

variable [MonoidalCategory D]

omit [Preadditive D] in
theorem unit_comm (f g : 𝟙_ D ⟶ 𝟙_ D) : f ≫ g = g ≫ f := by
  apply (cancel_epi (ρ_ (𝟙_ D)).hom).mp
  rw [← rightUnitor_naturality_assoc,← unitors_equal,← leftUnitor_naturality g,
    ← Category.assoc,← whisker_exchange,Category.assoc,unitors_equal,
    rightUnitor_naturality,← unitors_equal,leftUnitor_naturality_assoc]

omit [Preadditive D] in
theorem comm_of_iso {R : D} (e : R ≅ 𝟙_ D) (f g : R ⟶ R) : f ≫ g = g ≫ f := by
  have h := unit_comm (e.inv ≫ f ≫ e.hom) (e.inv ≫ g ≫ e.hom)
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e.hom).mp
  simpa using h

theorem excludes_unit (n : 𝟙 (𝟙_ D) ≠ 0)
    (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤)
    (r : X ⊓ Z = ⊥) (s : X ⊔ Z = ⊤)
    (t : Y ⊓ Z = ⊥) (u : Y ⊔ Z = ⊤) (e : F.obj E ≅ 𝟙_ D) : False := by
  have h := collapse F (fun f g => comm_of_iso e _ _) p q r s t u
  apply n
  rw [← e.inv_hom_id,← Category.id_comp e.hom,h,zero_comp,comp_zero]

end Direct
end ReturnComparison.Gaussian
