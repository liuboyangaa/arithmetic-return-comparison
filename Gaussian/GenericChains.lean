import Gaussian.ClosureWitness

/-! The ideal becomes invisible at the generic point, so the test
there asks directly that the head of the second sequence survive. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

structure Chains (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C] where
  X : C
  P : ℕ → C
  Q : ℕ → C
  first (j : ℕ) : P j ≅ (X ⊞ X) ⊗ P (j+1)
  second (j : ℕ) : Q j ≅ P 0 ⊗ Q (j+1)
  survives : 𝟙 (Q 0) ≠ 0

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]

def Towers.project (a : Towers C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesBinaryBiproducts F] (mul : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (p : 𝟙 (F.obj (a.Q 0)) ≠ 0) : Chains D where
  X := F.obj a.X
  P := F.obj ∘ a.P
  Q := F.obj ∘ a.Q
  first j := F.mapIso (a.first j) ≪≫ mul _ _ ≪≫ (F.mapBiprod _ _ ⊗ᵢ Iso.refl _)
  second j := F.mapIso (a.second j) ≪≫ mul _ _
  survives := p

theorem generic_source {B : Measures C} (t : ConstantTail B)
    (a : ∃ X, Neutral B X ∧ B.rank X = 1/2)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
    (mul : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (z : ∀ U, 𝟙 (F.obj U) = 0 → B.rank U = 0) : Nonempty (Chains D) := by
  obtain ⟨X,h,x⟩ := a
  have m : B.rank (X ⊞ X) = 1 := by rw [(B.sum X X).1,x];norm_num
  obtain ⟨P,p,b,k⟩ := t _ (neutral_sum B h h) m
  obtain ⟨Q,_,c,l⟩ := t _ p b
  refine ⟨⟨F.obj X,F.obj ∘ P,F.obj ∘ Q,fun j => ?_,fun j => ?_,?_⟩⟩
  · exact F.mapIso (Classical.choice (k j)) ≪≫ mul _ _ ≪≫ (F.mapBiprod _ _ ⊗ᵢ Iso.refl _)
  · exact F.mapIso (Classical.choice (l j)) ≪≫ mul _ _
  · exact fun g => one_ne_zero (c.symm.trans (z _ g))

def Chains.map (a : Chains C) (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Faithful]
    [PreservesBinaryBiproducts F] (mul : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) :
    Chains D where
  X := F.obj a.X
  P := F.obj ∘ a.P
  Q := F.obj ∘ a.Q
  first j := F.mapIso (a.first j) ≪≫ mul _ _ ≪≫ (F.mapBiprod _ _ ⊗ᵢ Iso.refl _)
  second j := F.mapIso (a.second j) ≪≫ mul _ _
  survives := by
    intro h
    apply a.survives
    apply F.map_injective
    rw [F.map_id,F.map_zero]
    exact h

end Arithmetic
end ReturnComparison.Gaussian
