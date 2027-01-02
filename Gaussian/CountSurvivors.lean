import Gaussian.LiftSimple

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
universe u v u' v' u'' v'' w
variable {A : Type u} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C : Type u''} [Category.{v''} C] [Abelian C]
  (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive]
  (P : A ⥤ C) [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (h : P.kernel ≤ T) {X U : A} {E : Type w} {d : C → E} {r : C → ℝ}

theorem discrete : Presented (Discrete ℕ) := by
  refine ⟨Discrete.mk,?_⟩
  rintro ⟨n⟩
  exact ⟨n,Occurs.iso (Iso.refl _)⟩

theorem family (U : ℕ → C) (g : Arithmetic.Additive r)
    (p : ∀ X, 𝟙 X ≠ 0 → 0 < r X) (b : ∀ {X Y}, (X ≅ Y) → d X = d Y) :
    {y | ∃ n S, Simple S ∧ Occurs (U n) S ∧ d S = y}.Countable := by
  let F := Discrete.functor U
  have : F.PreservesMonomorphisms := ⟨fun f _ => by infer_instance⟩
  have : F.PreservesEpimorphisms := ⟨fun f _ => by infer_instance⟩
  apply (countable_values discrete F g p b).mono
  rintro y ⟨n,S,j,a,e⟩
  exact ⟨⟨n⟩,S,j,a,e⟩

def remaining (T : ObjectProperty A) (P : A ⥤ C) (d : C → E) : Set E :=
  {y | ∃ X, ¬ T X ∧ Simple (P.obj X) ∧ d (P.obj X) = y}

include L h in
theorem countable_survivors (k : Presented D) (g : Arithmetic.Additive r)
    (p : ∀ X, 𝟙 X ≠ 0 → 0 < r X) (b : ∀ {X Y}, (X ≅ Y) → d X = d Y) :
    (remaining T P d).Countable := by
  obtain ⟨V,t⟩ := k
  have := Localization.essSurj L T.isoModSerre
  apply (family (fun n => P.obj (L.objPreimage (V n))) g p b).mono
  rintro y ⟨X,l,j,e⟩
  obtain ⟨n,a⟩ := t (L.obj X)
  let := SerreClassLocalization.abelian L T
  have z := (Occurs.iso (L.objObjPreimageIso (V n))).trans a
  exact ⟨n,P.obj X,j,lift_simple T L P h l z,e⟩

end Counted
end ReturnComparison.Gaussian
