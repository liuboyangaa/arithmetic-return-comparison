import Gaussian.NoCoherentEmbedding

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {A : Factor.Closure C} (V : Factor.Place A)

/- Objectwise isomorphisms of tensor products already suffice.
The unit is forced by essential surjectivity. -/
include V in
theorem no_equivalence (d : Factor.HasDoubles A) (e : C ≌ Obj L)
    (m : ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)) :
    False := by
  let k (X Y : C) := Classical.choice (m X Y)
  let Y := e.inverse.obj (𝟙_ (Obj L))
  let p : e.functor.obj Y ≅ 𝟙_ (Obj L) := e.counitIso.app _
  let X := e.functor.obj (𝟙_ C)
  let u : X ≅ 𝟙_ (Obj L) :=
    (ρ_ X).symm ≪≫ (Iso.refl X ⊗ᵢ p.symm) ≪≫ (k _ Y).symm ≪≫
      e.functor.mapIso (λ_ Y) ≪≫ p
  exact no_embedding V e.functor u k d

include V in
theorem no_reverse (d : Factor.HasDoubles A) (e : Obj L ≌ C)
    (m : ∀ X Y, Nonempty (e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)) :
    False := by
  apply no_equivalence V d e.symm
  intro X Y
  obtain ⟨p⟩ := m (e.inverse.obj X) (e.inverse.obj Y)
  exact ⟨e.functor.preimageIso ((e.counitIso.app (X ⊗ Y)) ≪≫
    ((e.counitIso.app X).symm ⊗ᵢ (e.counitIso.app Y).symm) ≪≫ p.symm)⟩

end Profile
end ReturnComparison.Gaussian
