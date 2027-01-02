import Gaussian.AdditiveMeasures
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! A purely categorical test. Two nested tensor divisibility
sequences, a binary biproduct and a proper injection. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

structure Towers (C : Type u) [Category.{v} C] [MonoidalCategory C] [Abelian C] where
  X : C
  P : ℕ → C
  Q : ℕ → C
  first (j : ℕ) : P j ≅ (X ⊞ X) ⊗ P (j+1)
  second (j : ℕ) : Q j ≅ P 0 ⊗ Q (j+1)
  J : C
  i : J ⟶ 𝟙_ C
  mono : Mono i
  nonzero : i ≠ 0
  f : J ⊗ Q 0 ⟶ Q 0
  inj : Mono f
  proper : ¬ Epi f

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Abelian D]

/-- Only objectwise tensor comparison is used. -/
def Towers.map (a : Towers C) (F : C ⥤ D) [F.Faithful] [F.PreservesZeroMorphisms]
    [F.PreservesMonomorphisms] [PreservesBinaryBiproducts F]
    (unit : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (mul : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) : Towers D where
  X := F.obj a.X
  P := F.obj ∘ a.P
  Q := F.obj ∘ a.Q
  first j := F.mapIso (a.first j) ≪≫ mul _ _ ≪≫ (F.mapBiprod _ _ ⊗ᵢ Iso.refl _)
  second j := F.mapIso (a.second j) ≪≫ mul _ _
  J := F.obj a.J
  i := F.map a.i ≫ unit.hom
  mono := by have := a.mono; infer_instance
  nonzero := by
    intro h
    apply a.nonzero
    apply F.map_injective
    rw [F.map_zero]
    exact (cancel_mono unit.hom).mp (h.trans zero_comp.symm)
  f := (mul a.J (a.Q 0)).inv ≫ F.map a.f
  inj := by have := a.inj; infer_instance
  proper := by
    intro h
    apply a.proper
    apply F.epi_of_epi_map
    rw [← Iso.hom_inv_id_assoc (mul a.J (a.Q 0)) (F.map a.f)]
    infer_instance

omit [Abelian C] [Abelian D] in
theorem iso_unit (e : C ≌ D)
    (m : ∀ X Y, e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y) :
    Nonempty (e.functor.obj (𝟙_ C) ≅ 𝟙_ D) := by
  let Y := e.inverse.obj (𝟙_ D)
  let p : e.functor.obj Y ≅ 𝟙_ D := e.counitIso.app _
  let X := e.functor.obj (𝟙_ C)
  exact ⟨(ρ_ X).symm ≪≫ (Iso.refl X ⊗ᵢ p.symm) ≪≫ (m _ Y).symm ≪≫
    e.functor.mapIso (λ_ Y) ≪≫ p⟩

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem invariant (e : C ≌ D)
    (m : ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)) :
    Nonempty (Towers C) ↔ Nonempty (Towers D) := by
  let k (X Y : C) := Classical.choice (m X Y)
  constructor
  · rintro ⟨a⟩
    obtain ⟨u⟩ := iso_unit e k
    exact ⟨a.map e.functor u k⟩
  · rintro ⟨a⟩
    let t (X Y : D) : e.inverse.obj (X ⊗ Y) ≅ e.inverse.obj X ⊗ e.inverse.obj Y :=
      e.functor.preimageIso ((e.counitIso.app (X ⊗ Y)) ≪≫
        ((e.counitIso.app X).symm ⊗ᵢ (e.counitIso.app Y).symm) ≪≫
          (k (e.inverse.obj X) (e.inverse.obj Y)).symm)
    obtain ⟨u⟩ := iso_unit e.symm t
    exact ⟨a.map e.inverse u t⟩

end Arithmetic
end ReturnComparison.Gaussian
