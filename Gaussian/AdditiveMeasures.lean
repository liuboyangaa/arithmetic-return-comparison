import Gaussian.NeutralSubobjects
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]

open scoped ZeroObject

def Additive (w : C → ℝ) : Prop := ∀ S : ShortComplex C, S.ShortExact →
  w S.X₂ = w S.X₁ + w S.X₃

variable {w : C → ℝ}

theorem plus (h : Additive w) (X Y : C) : w (X ⊞ Y) = w X + w Y := by
  let S := ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
  let s : S.Splitting :=
    ⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
  exact h S s.shortExact

theorem vacuous (h : Additive w) (X : C) (e : 𝟙 X = 0) : w X = 0 := by
  let S := ShortComplex.mk (𝟙 X) (𝟙 X) (by rw [Category.id_comp,e])
  let s : S.Splitting :=
    ⟨𝟙 X,𝟙 X,Category.id_comp _,Category.id_comp _,by
      change 𝟙 X ≫ 𝟙 X + 𝟙 X ≫ 𝟙 X = 𝟙 X
      rw [Category.id_comp,e,add_zero]⟩
  have p : w X = w X + w X := h S s.shortExact
  exact add_left_cancel (p.symm.trans (add_zero _).symm)

theorem value_iso (h : Additive w) {X Y : C} (e : X ≅ Y) : w X = w Y := by
  let S := ShortComplex.mk e.hom (0 : Y ⟶ 0) comp_zero
  let s : S.Splitting :=
    ⟨e.inv,0,e.hom_inv_id,by exact (zero_comp.trans (id_zero (C := C)).symm),
      by change e.inv ≫ e.hom + (0 : Y ⟶ 0) ≫ 0 = 𝟙 Y; simp⟩
  have p : w Y = w X + w 0 := h S s.shortExact
  rwa [vacuous h _ (id_zero (C := C)),add_zero,eq_comm] at p

theorem pieces (h : Additive w) {X Y : C} (f : X ⟶ Y) :
    w X = w (kernel f) + w (image f) := by
  have a : kernel.ι f ≫ factorThruImage f = 0 := by
    apply (cancel_mono (image.ι f)).mp
    rw [Category.assoc,image.fac,kernel.condition,zero_comp]
  let S := ShortComplex.mk (kernel.ι f) (factorThruImage f) a
  have c : IsLimit (KernelFork.ofι (kernel.ι f) a) := by
    refine KernelFork.IsLimit.ofι' _ _ (fun k p => ?_)
    have q : k ≫ f = 0 := by rw [← image.fac f,← Category.assoc,p,zero_comp]
    exact ⟨kernel.lift f k q,kernel.lift_ι _ _ _⟩
  have t : S.Exact := ShortComplex.exact_of_f_is_kernel S c
  exact h S (ShortComplex.ShortExact.mk' t (by dsimp [S];infer_instance) (by dsimp [S];infer_instance))

end Arithmetic
end ReturnComparison.Gaussian
