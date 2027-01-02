import Gaussian.CountableHull

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable (U : ℕ → A)

def rep (a : Word) : (hull U).FullSubcategory := ⟨eval U a,word U a⟩

theorem presented : Presented (hull U).FullSubcategory := by
  let : Nonempty Word := ⟨.unit⟩
  obtain ⟨f,h⟩ := exists_surjective_nat Word
  refine ⟨fun n => rep U (f n),fun Y => ?_⟩
  obtain ⟨a,W,i,p,m,e⟩ := Y.property
  obtain ⟨n,rfl⟩ := h a
  let Z : (hull U).FullSubcategory := ⟨W,(hull U).prop_of_mono i (word U _)⟩
  refine ⟨n,Z,ObjectProperty.homMk i,ObjectProperty.homMk p,?_,?_⟩
  · exact (hull U).ι.mono_of_mono_map m
  · exact (hull U).ι.epi_of_epi_map e

theorem minimal (R : ObjectProperty A) [R.IsMonoidal]
    [R.IsClosedUnderSubobjects] [R.IsClosedUnderQuotients] [R.IsClosedUnderBinaryProducts]
    (k : ∀ n, R (U n)) : hull U ≤ R := by
  have h (a : Word) : R (eval U a) := by
    induction a with
    | unit => exact R.prop_unit
    | entry n => exact k n
    | prod _ _ i j => exact ObjectProperty.prop_tensor i j
    | sum _ _ i j => exact R.prop_of_iso (biprod.isoProd _ _).symm (R.prop_prod _ _ i j)
  rintro Y ⟨a,W,i,p,m,e⟩
  exact R.prop_of_epi p (R.prop_of_mono i (h a))

theorem exact_limits : PreservesFiniteLimits (hull U).ι := by
  apply ((Functor.preservesFiniteLimits_tfae (hull U).ι).out 3 4).mp
  exact (hull U).preservesKernels_ι

theorem exact_colimits : PreservesFiniteColimits (hull U).ι := by
  apply ((Functor.preservesFiniteColimits_tfae (hull U).ι).out 3 4).mp
  exact (hull U).preservesCokernels_ι

end Window
end ReturnComparison.Gaussian
