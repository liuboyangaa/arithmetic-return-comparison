import Gaussian.DistributiveCollapse
import Gaussian.GenericUnit

/-! An assignment carrying the complementary midpoint pairs
cannot take any interval even to an object isomorphic to
the generic tensor unit. No numerical compatibility is asked. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Cuts
open GaussianFoundations GaussianFoundations.Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X Y : L.Sub ι}
    {Q : L.Sub Unit} {S : Set Site}

open CategoryTheory CategoryTheory.MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {E : C}

theorem excludes_simple (l : X ≤ Y) (f : L.Sub ι → Subobject E)
    (h : Carries X Y ⊥ ⊤ f) : ¬ Simple E := by
  intro e
  have := (simple_iff_subobject_isSimpleOrder E).mp e
  exact no_simple l f h

theorem misses_unit [MonoidalCategory C] (A : GenericUnit.Laws C)
    (l : X ≤ Y) (f : L.Sub ι → Subobject E) (h : Carries X Y ⊥ ⊤ f)
    (e : E ≅ 𝟙_ C) : False :=
  excludes_simple l f h ((Simple.iff_of_iso e).mpr (GenericUnit.simple A))

end Cuts
end ReturnComparison.Gaussian
