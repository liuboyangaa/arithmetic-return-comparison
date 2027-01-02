import Gaussian.BlockDiamond
import Gaussian.TensorCancellation

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

universe u v
variable {D : Type u} [Category.{v} D] [Preadditive D]
  (F : Obj L ⥤ D) [F.Additive]

theorem commutative_image
    (h : ∀ f g : BlockObj L ⟶ BlockObj L, F.map f ≫ F.map g = F.map g ≫ F.map f) :
    𝟙 (F.obj (BlockObj L)) = 0 := by
  obtain ⟨X,Y,Z,⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩,_⟩ := block_diamond L
  exact Direct.collapse F h p q r s t u

theorem not_unit [MonoidalCategory D] (n : 𝟙 (𝟙_ D) ≠ 0)
    (e : F.obj (BlockObj L) ≅ 𝟙_ D) : False := by
  obtain ⟨X,Y,Z,⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩,_⟩ := block_diamond L
  exact Direct.excludes_unit F n p q r s t u e

theorem not_invertible [MonoidalCategory D] {T S : D}
    (n : 𝟙 (F.obj (BlockObj L)) ≠ 0)
    (u : F.obj (BlockObj L) ⊗ T ≅ 𝟙_ D) (v : T ⊗ S ≅ 𝟙_ D) : False :=
  n (commutative_image F (fun _ _ => Direct.comm_of_inverse u v _ _))

end Coherent
end ReturnComparison.Gaussian
