import Gaussian.UnitDivision
import Gaussian.ClosureWitness

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}
variable [MonoidalCategory C]
open Grading

/-- These are just the generic rank and exact tensor clauses.
No division-ring hypothesis on the generic unit is needed. -/
structure GenericRank (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] where
  r : C → ℝ
  add : Arithmetic.Additive r
  pos : ∀ X, 𝟙 X ≠ 0 → 0 < r X
  one : r (𝟙_ C) = 1
  mul : ∀ X Y, r (X ⊗ Y) = r X * r Y
  mono : ∀ T : C, (tensorRight T).PreservesMonomorphisms
  epi : ∀ T : C, (tensorRight T).PreservesEpimorphisms

def GenericRank.scale (g : GenericRank C) : Scale C := by
  let j : Arithmetic.Additive (fun _ : C => (0:ℝ)) := fun _ _ => (zero_add _).symm
  let M := accounting g.r _ g.add j (fun X n => Or.inl (g.pos X n))
  refine Rigid.scale (M := M) ⟨g.add,j,g.one,g.mul,?_,?_,?_⟩
  · intro X _ _ p
    exact by_contra fun n => (g.pos X n).ne' p
  · intro T _ _
    exact g.mono T
  · intro T _ _
    exact g.epi T

theorem sums [BraidedCategory C] [∀ T : C, (tensorLeft T).Additive] : Sums C := by
  intro X Y Z
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft Z)
  exact ⟨β_ _ _ ≪≫ (tensorLeft Z).mapBiprod X Y ≪≫ biprod.mapIso (β_ _ _) (β_ _ _)⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [MonoidalCategory D]

theorem descend_sums (a : Sums C) (F : C ⥤ D) [F.Additive] [F.EssSurj]
    (q : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) : Sums D := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  intro X Y Z
  let x := F.objPreimage X
  let y := F.objPreimage Y
  let z := F.objPreimage Z
  let i (W : D) := F.objObjPreimageIso W
  let b : X ⊞ Y ≅ F.obj (x ⊞ y) :=
    biprod.mapIso (i X).symm (i Y).symm ≪≫ (F.mapBiprod _ _).symm
  exact ⟨(b ⊗ᵢ (i Z).symm) ≪≫ (q _ _).symm ≪≫ F.mapIso (a x y z).some ≪≫
    F.mapBiprod _ _ ≪≫ biprod.mapIso
      (q _ _ ≪≫ (i X ⊗ᵢ i Z)) (q _ _ ≪≫ (i Y ⊗ᵢ i Z))⟩

end Rigid
end ReturnComparison.Gaussian
