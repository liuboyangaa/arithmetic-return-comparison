import Gaussian.RankSerre
import Mathlib.CategoryTheory.Simple

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {S T K X Y : C}

def Occurs (X S : C) : Prop :=
  ∃ (W : C) (i : W ⟶ X) (p : W ⟶ S), Mono i ∧ Epi p

theorem split [Simple S] (k : K ⟶ X) (f : X ⟶ Y)
    (lift : ∀ {V : C} (l : V ⟶ X), l ≫ f = 0 → ∃ b, b ≫ k = l)
    (a : Occurs X S) : Occurs K S ∨ Occurs Y S := by
  obtain ⟨W,i,p,mi,ep⟩ := a
  let g := i ≫ f
  let e := factorThruImage g
  by_cases h : kernel.ι e ≫ p = 0
  · right
    exact ⟨image g, image.ι g, Abelian.epiDesc e p h, inferInstance,
      epi_of_epi_fac (Abelian.comp_epiDesc e p h)⟩
  · left
    have z : (kernel.ι e ≫ i) ≫ f = 0 := by
      rw [Category.assoc]
      change kernel.ι e ≫ g = 0
      refine (congrArg (kernel.ι e ≫ ·) (image.fac g).symm).trans ?_
      rw [← Category.assoc]
      exact (congrArg (· ≫ image.ι g) (kernel.condition e)).trans zero_comp
    obtain ⟨b,hb⟩ := lift _ z
    exact ⟨_,b,_,mono_of_mono_fac hb,epi_of_nonzero_to_simple h⟩

theorem split_mono [Simple S] (k : K ⟶ X) [Mono k] (a : Occurs X S) :
    Occurs K S ∨ Occurs (cokernel k) S :=
  split k (cokernel.π k) (fun l h => ⟨Abelian.monoLift k l h,Abelian.monoLift_comp k l h⟩) a

theorem split_kernel [Simple S] (f : X ⟶ Y) (a : Occurs X S) :
    Occurs (kernel f) S ∨ Occurs Y S :=
  split (kernel.ι f) f (fun l h => ⟨kernel.lift f l h,kernel.lift_ι f l h⟩) a

theorem simple_iso [Simple S] [Simple T] (h : Occurs S T) : Nonempty (S ≅ T) := by
  obtain ⟨W,i,p,mi,ep⟩ := h
  have n : p ≠ 0 := by
    intro z
    apply id_nonzero T
    apply (cancel_epi p).mp
    rw [Category.comp_id,comp_zero,z]
  have m : i ≠ 0 := by
    intro z
    have e : 𝟙 W = 0 := (cancel_mono i).mp (by rw [Category.id_comp,zero_comp,z])
    exact n ((Category.id_comp p).symm.trans (by rw [e,zero_comp]))
  have := isIso_of_mono_of_nonzero m
  have : Simple W := Simple.of_iso (asIso i)
  have := isIso_of_epi_of_nonzero n
  exact ⟨(asIso i).symm ≪≫ asIso p⟩

end Counted
end ReturnComparison.Gaussian
