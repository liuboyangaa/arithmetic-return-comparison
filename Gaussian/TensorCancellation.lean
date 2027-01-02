import Gaussian.UnitEndomorphisms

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
theorem cancel_tensor {R T S : D} (v : T ⊗ S ≅ 𝟙_ D) {f g : R ⟶ R}
    (e : f ▷ T = g ▷ T) : f = g := by
  have m := congrArg (fun h => h ▷ S) e
  have t : f ▷ (T ⊗ S) = g ▷ (T ⊗ S) := by
    apply (cancel_epi (α_ R T S).hom).mp
    simpa only [associator_naturality_left] using
      congrArg (fun h => h ≫ (α_ R T S).hom) m
  have z : f ▷ 𝟙_ D = g ▷ 𝟙_ D := by
    apply (cancel_epi (R ◁ v.hom)).mp
    rw [whisker_exchange,whisker_exchange,t]
  apply (cancel_epi (ρ_ R).hom).mp
  rw [← rightUnitor_naturality,← rightUnitor_naturality,z]

omit [Preadditive D] in
theorem comm_of_inverse {R T S : D} (u : R ⊗ T ≅ 𝟙_ D) (v : T ⊗ S ≅ 𝟙_ D)
    (f g : R ⟶ R) : f ≫ g = g ≫ f := by
  apply cancel_tensor v
  rw [comp_whiskerRight,comp_whiskerRight]
  exact comm_of_iso u _ _

end Direct
end ReturnComparison.Gaussian
