import Gaussian.ComplementRetracts

/-! No additive image of a complemented diamond can have a
nonzero identity and commuting images of all endomorphisms.
No faithfulness, exactness, tensor structure or rank is required. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Direct
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {E : C}
  {X Y Z : Subobject E}
variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]

theorem kill (comm : ∀ f g : E ⟶ E, F.map f ≫ F.map g = F.map g ≫ F.map f)
    (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤)
    (r : X ⊓ Z = ⊥) (s : X ⊔ Z = ⊤)
    (t : Y ⊓ Z = ⊥) (u : Y ⊔ Z = ⊤) : F.map X.arrow = 0 := by
  obtain ⟨a,h,k⟩ := retract p q
  obtain ⟨b,h',k'⟩ := retract r s
  have e := comm (a ≫ X.arrow) (b ≫ X.arrow)
  rw [← F.map_comp,← F.map_comp,Category.assoc,← Category.assoc X.arrow b,h',
    Category.id_comp,Category.assoc b,← Category.assoc X.arrow a,h,Category.id_comp] at e
  have z : F.map (a ≫ X.arrow) = 0 := by
    apply mapped_joint F t u
    · rw [← F.map_comp,← Category.assoc,k,zero_comp,F.map_zero]
    · rw [e,← F.map_comp,← Category.assoc,k',zero_comp,F.map_zero]
  have w := congrArg (fun f => F.map X.arrow ≫ f) z
  rw [← F.map_comp,← Category.assoc,h,Category.id_comp,comp_zero] at w
  exact w

theorem collapse (comm : ∀ f g : E ⟶ E, F.map f ≫ F.map g = F.map g ≫ F.map f)
    (p : X ⊓ Y = ⊥) (q : X ⊔ Y = ⊤)
    (r : X ⊓ Z = ⊥) (s : X ⊔ Z = ⊤)
    (t : Y ⊓ Z = ⊥) (u : Y ⊔ Z = ⊤) : 𝟙 (F.obj E) = 0 := by
  apply mapped_joint F p q
  · rw [Category.comp_id,kill F comm p q r s t u]
  · rw [Category.comp_id,kill F comm ((inf_comm ..).trans p) ((sup_comm ..).trans q) t u r s]

end Direct
end ReturnComparison.Gaussian
