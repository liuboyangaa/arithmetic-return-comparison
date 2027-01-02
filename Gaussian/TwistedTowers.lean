import Gaussian.InvertibleAction

noncomputable section
namespace ReturnComparison.Gaussian
namespace Grading
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

variable (R : Data C) {X Y : C} {U V : C}
open CategoryTheory.ObjectProperty
theorem untwist (b : ¬ High R 1 (𝟙_ C)) (a : Twist X Y) : Rel R X Y := by
  obtain ⟨I,J,⟨p⟩,⟨q⟩⟩ := a
  exact chain R (iso R p) (attach R _ (right_weight R b (iso R q)))

omit [Abelian C] in
theorem twist_congr (e : X ≅ Y) (p : U ≅ V) (h : Twist Y U) : Twist X V := by
  obtain ⟨I,J,⟨t⟩,q⟩ := h
  exact ⟨I,J,⟨e ≪≫ t ≪≫ (p ⊗ᵢ Iso.refl I)⟩,q⟩

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [Abelian B]
  (F : B ⥤ C) [F.PreservesZeroMorphisms] [PreservesBinaryBiproducts F]
  (m : ∀ X Y, Twist (F.obj (X ⊗ Y)) (F.obj X ⊗ F.obj Y))

include m in
theorem rank_loss (a : Arithmetic.Towers B) : R.total (F.obj (a.Q 0)) = 0 := by
  by_contra k
  have b := low_unit R k
  have step {Z U V : B} (e : Z ≅ U ⊗ V) : Rel R (F.obj Z) (F.obj U ⊗ F.obj V) :=
    chain R (iso _ (F.mapIso e)) (untwist R b (m U V))
  exact no_diagram R _ _ (iso R (F.mapBiprod a.X a.X)) (F.obj ∘ a.P) (F.obj ∘ a.Q)
    (fun j => step (a.first j)) (fun j => step (a.second j)) k

/-- Test against every ideal of any invertible object. -/
def Detects (R : Data C) : Prop :=
  ∀ {I J V W K Z : C}, (V ⊗ W ≅ 𝟙_ C) → (I ⊗ J ≅ 𝟙_ C) →
    ∀ (i : K ⟶ V) [Mono i], i ≠ 0 →
      ∀ (f : (K ⊗ Z) ⊗ I ⟶ Z) [Mono f], ¬ Epi f → R.total Z ≠ 0

include m in
theorem no_twisted_functor (a : Arithmetic.Towers B) (t : Detects R)
    [F.Faithful] [F.PreservesMonomorphisms]
    (u : ∃ W, Nonempty (F.obj (𝟙_ B) ⊗ W ≅ 𝟙_ C)) : False := by
  obtain ⟨W,⟨w⟩⟩ := u
  obtain ⟨I,J,⟨p⟩,⟨q⟩⟩ := m a.J (a.Q 0)
  have := a.mono
  have := a.inj
  refine t w q.symm (F.map a.i) ?_ (p.inv ≫ F.map a.f) ?_ (rank_loss R F m a)
  · intro h
    exact a.nonzero (F.map_injective (h.trans (F.map_zero _ _).symm))
  · intro h
    apply a.proper
    apply F.epi_of_epi_map
    rw [← Iso.hom_inv_id_assoc p (F.map a.f)]
    infer_instance

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem no_twisted_equivalence (a : Arithmetic.Towers B) (t : Detects R) (e : B ≌ C)
    (p : ∀ X Y, Twist (e.functor.obj (X ⊗ Y)) (e.functor.obj X ⊗ e.functor.obj Y)) :
    False := no_twisted_functor R e.functor p a t (unit_twist e.functor p)

end Grading
end ReturnComparison.Gaussian
