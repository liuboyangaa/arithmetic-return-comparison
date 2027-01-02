import Gaussian.BundleReconstruction
import Gaussian.GaussianPresentation

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Statement
open GaussianFoundations.Lin.Sub GaussianFoundations.Sheaf

variable (L : Lin) [World L]

def bundles : ObjectProperty (Obj L) := IsBundle

theorem gaussian_covers : Covers (bundles L).ι := by
  intro X
  let W : Obj L := ⟨X.shape,⊥,X.top,bot_le⟩
  let p : W ⟶ X := incl (a := bot_le) (b := X.le) bot_le le_rfl
  have h : IsBundle W := bundle_iff.mpr (saturated_bot _)
  have e : Epi p := GaussianFoundations.Converse.epi_iff.mpr
    (le_sup_left.trans (range_incl ..).ge)
  exact ⟨⟨W,h⟩,p,e⟩

theorem gaussian_hereditary : Hereditary (bundles L).ι := by
  intro X Y i _
  have h : IsBundle X := Bridge.bundle_of_inj (show IsBundle Y.obj from Y.property)
    (Bridge.ev_unit_inj i)
  exact ⟨⟨X,h⟩,⟨Iso.refl X⟩⟩

theorem gaussian_bundles : ExtremalPresentation (bundles L).FullSubcategory :=
  to_bundles _ (gaussian_covers L) (gaussian_hereditary L) (gaussian L)

end Counted
end ReturnComparison.Gaussian
