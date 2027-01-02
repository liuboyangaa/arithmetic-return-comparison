import Gaussian.CanonicalFiber
import Gaussian.TwistedTowers

noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) [h : (torsion R).isoModSerre.IsMonoidal]
open CategoryTheory.ObjectProperty
variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [Abelian B]
theorem canonical :
    ¬ Nonempty (Arithmetic.Chains (Serre.Fiber (torsion R))) := by
  rintro ⟨t⟩
  exact no_quotient_chains R (Serre.project _) (Serre.tensor _) t

theorem canonical_twists (t : Arithmetic.Chains B) :
    ¬ Nonempty (Assignment B (Serre.Fiber (torsion R))) := by
  rintro ⟨u⟩
  exact no_assignment R (Serre.project _) (Serre.unit _) (Serre.tensor _) t u

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem both {D : Type*} [Category* D] [MonoidalCategory D] [Abelian D]
    (e : B ≌ D)
    (m : ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)) :
    Nonempty (Arithmetic.Chains B) ↔ Nonempty (Arithmetic.Chains D) := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.map e.functor (fun X Y => Classical.choice (m X Y))⟩
  · rintro ⟨t⟩
    refine ⟨t.map e.inverse (fun X Y => ?_)⟩
    let p := Classical.choice (m (e.inverse.obj X) (e.inverse.obj Y))
    exact e.functor.preimageIso (e.counitIso.app _ ≪≫
      ((e.counitIso.app X).symm ⊗ᵢ (e.counitIso.app Y).symm) ≪≫ p.symm)

end Grading
end ReturnComparison.Gaussian
