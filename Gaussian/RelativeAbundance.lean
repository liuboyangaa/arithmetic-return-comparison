import Gaussian.SimpleInvertibles
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u'} [Category.{v'} A] [MonoidalCategory A]
  {B : Type u''} [Category.{v''} B]

theorem misses (S : Set ℝ) (c : S.Countable) : ∃ t : ℝ, 0 < t ∧ t ∉ S := by
  by_contra! h
  apply Set.not_countable_univ (α := ℝ)
  have j := (c.image (fun t => t - 1)).union (c.image (fun t => 1 - t))
  apply j.mono
  intro x _
  rcases le_total 0 x with m|m
  · exact Or.inl ⟨x+1,h _ (by linarith),by dsimp;ring⟩
  · exact Or.inr ⟨1-x,h _ (by linarith),by dsimp;ring⟩

/-- The positive-rank clause of relative closure, with the
coherent rank defined by restriction to the generic fiber. -/
def AllRanks (P : A ⥤ C) (g : GenericRank C) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ X, UnitObj X ∧ g.r (P.obj X) = t

omit [Abelian C] [BraidedCategory C] in
theorem map_unit (P : A ⥤ C) (e : P.obj (𝟙_ A) ≅ 𝟙_ C)
    (m : ∀ X Y, P.obj (X ⊗ Y) ≅ P.obj X ⊗ P.obj Y)
    {X : A} (i : UnitObj X) : UnitObj (P.obj X) := by
  obtain ⟨Y,⟨j⟩⟩ := i
  exact ⟨P.obj Y,⟨(m X Y).symm ≪≫ P.mapIso j ≪≫ e⟩⟩

variable (P : A ⥤ C) (e : P.obj (𝟙_ A) ≅ 𝟙_ C)
    (m : ∀ X Y, P.obj (X ⊗ Y) ≅ P.obj X ⊗ P.obj Y)
    (g : GenericRank C) (a : AllRanks P g)

omit [BraidedCategory C] in
include e m a in
theorem generic_abundance : ∀ t : ℝ, 0 < t → ∃ U, UnitObj U ∧ g.r U = t := by
  intro t ht
  obtain ⟨X,i,b⟩ := a t ht
  exact ⟨P.obj X,map_unit P e m i,b⟩

include e m a in
theorem unpresented [P.PreservesMonomorphisms] [P.PreservesEpimorphisms] :
    ¬ Presented A := by
  intro b
  obtain ⟨t,j,k⟩ := misses _ (scarce b P g)
  obtain ⟨X,i,r⟩ := a t j
  exact k ⟨X,P.obj X,map_unit P e m i,Occurs.iso (Iso.refl _),r⟩

include e m a in
theorem generic_unpresented : ¬ Presented C := by
  intro b
  obtain ⟨t,j,k⟩ := misses _ (scarce b (𝟭 C) g)
  obtain ⟨X,i,r⟩ := generic_abundance P e m g a t j
  exact k ⟨X,X,i,Occurs.iso (Iso.refl _),r⟩

end Counted
end ReturnComparison.Gaussian
