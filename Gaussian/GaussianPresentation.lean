import Gaussian.CountablePresentation
import Gaussian.WorldFibers
import Mathlib.Tactic.DeriveCountable

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Statement

/-- A separate countable code avoids adding an instance to the source. -/
inductive Code
  | unit | block | sum (s t : Code) | prod (s t : Code)
  deriving Countable

def decode : Code → Shape
  | .unit => .unit
  | .block => .block
  | .sum s t => .sum (decode s) (decode t)
  | .prod s t => .prod (decode s) (decode t)

theorem onto : Function.Surjective decode := by
  intro s
  induction s with
  | unit => exact ⟨.unit,rfl⟩
  | block => exact ⟨.block,rfl⟩
  | sum _ _ ih jh =>
    obtain ⟨i,rfl⟩ := ih
    obtain ⟨j,rfl⟩ := jh
    exact ⟨.sum i j,rfl⟩
  | prod _ _ ih jh =>
    obtain ⟨i,rfl⟩ := ih
    obtain ⟨j,rfl⟩ := jh
    exact ⟨.prod i j,rfl⟩

variable (L : Lin) [World L]

def ambient (s : Shape) : Obj L := ⟨s,⊥,⊤,bot_le⟩

theorem presentation (X : Obj L) : Occurs (ambient L X.shape) X := by
  obtain ⟨s,b,t,h⟩ := X
  let W : Obj L := ⟨s,⊥,t,bot_le⟩
  let i : W ⟶ ambient L s := incl le_rfl le_top
  let p : W ⟶ (⟨s,b,t,h⟩ : Obj L) := incl bot_le le_rfl
  refine ⟨W,i,p,mono_iff.mpr ?_,epi_iff.mpr ?_⟩
  · exact (ker_incl ..).trans_le inf_le_right
  · exact le_sup_left.trans (range_incl ..).ge

theorem gaussian : Presented (Obj L) := by
  let : Nonempty Code := ⟨.unit⟩
  obtain ⟨f,k⟩ := exists_surjective_nat Code
  refine ⟨fun n => ambient L (decode (f n)),fun X => ?_⟩
  obtain ⟨n,h⟩ := (onto.comp k) X.shape
  exact ⟨n,by change Occurs (ambient L ((decode ∘ f) n)) X; rw [h]; exact presentation L X⟩

open CategoryTheory.ObjectProperty

theorem gaussian_generic : Presented (Profile.Generic L) := by
  let P := Grading.torsion (Profile.grading L)
  let F := Serre.project P
  have := SerreClassLocalization.preservesFiniteLimits F P
  have := SerreClassLocalization.preservesFiniteColimits F P
  have := Localization.essSurj F P.isoModSerre
  exact (gaussian L).push F (of_surj _)

end Counted
end ReturnComparison.Gaussian
