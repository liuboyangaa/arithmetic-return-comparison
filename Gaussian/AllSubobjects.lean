import Gaussian.HullUniversal

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.Limits
universe u v
variable {A : Type u} [Category.{v} A]
  {R : ObjectProperty A} [R.IsClosedUnderSubobjects] [R.ι.PreservesMonomorphisms]
  {X : R.FullSubcategory}

def outside (T : Subobject X) : Subobject X.obj := Subobject.mk (R.ι.map T.arrow)

omit [R.IsClosedUnderSubobjects] in
theorem outside_mk {Y : R.FullSubcategory} (f : Y ⟶ X) [Mono f] :
    outside (Subobject.mk f) = Subobject.mk (R.ι.map f) := by
  unfold outside
  refine Subobject.mk_eq_mk_of_comm _ _ (R.ι.mapIso (Subobject.underlyingIso f)) ?_
  exact (R.ι.map_comp _ _).symm.trans (R.ι.congr_map (Subobject.underlyingIso_hom_comp_eq_mk f))

omit [R.IsClosedUnderSubobjects] in
theorem outside_le (S T : Subobject X) : outside S ≤ outside T ↔ S ≤ T := by
  constructor
  · intro h
    let k := Subobject.ofMkLEMk (R.ι.map S.arrow) (R.ι.map T.arrow) h
    apply Subobject.le_of_comm (R.ι.preimage k)
    apply R.ι.map_injective
    rw [R.ι.map_comp,R.ι.map_preimage]
    exact Subobject.ofMkLEMk_comp h
  · intro h
    exact Subobject.mk_le_mk_of_comm (R.ι.map (Subobject.ofLE S T h))
      ((R.ι.map_comp _ _).symm.trans (R.ι.congr_map (Subobject.ofLE_arrow h)))

theorem outside_bijective : Function.Bijective (outside (X := X)) := by
  constructor
  · intro S T e
    exact le_antisymm ((outside_le _ _).mp e.le) ((outside_le _ _).mp e.ge)
  · intro Y
    let W : R.FullSubcategory := ⟨_,R.prop_of_mono Y.arrow X.property⟩
    let i : W ⟶ X := ObjectProperty.homMk Y.arrow
    have : Mono i := R.ι.mono_of_mono_map (show Mono Y.arrow from inferInstance)
    exact ⟨Subobject.mk i,(outside_mk i).trans Y.mk_arrow⟩

def allSubobjects (X : R.FullSubcategory) : Subobject X ≃o Subobject X.obj where
  toEquiv := Equiv.ofBijective outside outside_bijective
  map_rel_iff' := outside_le _ _

end Window
end ReturnComparison.Gaussian
