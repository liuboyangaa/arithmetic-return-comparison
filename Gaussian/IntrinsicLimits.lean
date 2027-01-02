import Gaussian.ActualGrading

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {T : Grade}
open CategoryTheory.Limits
/-- This invariant has no grading, rank, degree or chosen place in its statement. -/
theorem no_towers (L : Lin) [World L] [Sheaves L] : ¬ Nonempty (Arithmetic.Towers (Obj L)) := by
  rintro ⟨a⟩
  have := a.mono
  have := a.inj
  exact Grading.no_chains (grading L) a.X a.P a.Q (fun j => Grading.iso _ (a.first j))
    (fun j => Grading.iso _ (a.second j)) (test a.i a.nonzero a.f a.proper).ne'

universe u v u' v'
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [Abelian D]
  {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [Abelian B]
  (F : Obj L ⥤ D) [F.IsLocalization (Grading.torsion (grading L)).isoModSerre] [F.Additive]

include F in
theorem no_quotient (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) :
    ¬ Nonempty (Arithmetic.Chains D) := by
  rintro ⟨a⟩
  exact Grading.no_quotient_chains (grading L) F m a

include F in
theorem no_twists (unit : F.obj (𝟙_ (Obj L)) ≅ 𝟙_ D)
    (m : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)
    (a : Arithmetic.Chains B) : ¬ Nonempty (Grading.Assignment B D) := by
  rintro ⟨f⟩
  exact Grading.no_assignment (grading L) F unit m a f

end Profile
end ReturnComparison.Gaussian
