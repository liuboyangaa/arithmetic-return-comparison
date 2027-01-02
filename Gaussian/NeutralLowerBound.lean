import Gaussian.PlaceLine
import Gaussian.DoubleBound
import Gaussian.RankThreshold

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
  (G : C ⥤ Obj L) [G.Faithful] [G.PreservesMonomorphisms] [G.PreservesZeroMorphisms]
  (unit : G.obj (𝟙_ C) ≅ 𝟙_ (Obj L))
  (mul : ∀ X Y, G.obj (X ⊗ Y) ≅ G.obj X ⊗ G.obj Y)

include V unit mul in
theorem positive_image {X : C} (h : A.neutral X) (r : A.rank X = 1) :
    0 < rank (G.obj X) := by
  obtain ⟨f,_,p⟩ := Factor.proper V h r
  have := V.mono
  apply test (G.map V.i ≫ unit.hom) _ ((mul _ _).inv ≫ G.map f)
  · intro e
    apply p
    apply G.epi_of_epi_map
    rw [← Iso.hom_inv_id_assoc (mul V.J X) (G.map f)]
    infer_instance
  · intro e
    apply Factor.nonzero_line V
    apply G.map_injective
    rw [G.map_zero]
    exact (cancel_mono unit.hom).mp (e.trans zero_comp.symm)

include V unit mul in
theorem neutral_bound {X : C} (h : A.neutral X) (r : 0 < A.rank X) :
    1 ≤ rank (G.obj X) := by
  obtain ⟨I,i,p⟩ := A.grades _ (inv_pos.mpr r)
  obtain ⟨q,s⟩ := A.product X I h i
  rw [p,mul_inv_cancel₀ r.ne'] at s
  obtain ⟨P,u,w⟩ := A.sequence (fun _ => X ⊗ I) (fun _ => ⟨q,s⟩)
  refine threshold (G.obj ∘ P) (fun _ => G.obj I) (fun j => ?_)
    (positive_image V G unit mul (u 0).1 (u 0).2).ne'
  obtain ⟨e⟩ := w j
  exact ⟨G.mapIso e ≪≫ mul _ _ ≪≫ (mul X I ⊗ᵢ Iso.refl _)⟩

end Profile
end ReturnComparison.Gaussian
