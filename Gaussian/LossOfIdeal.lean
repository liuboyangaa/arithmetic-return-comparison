import Gaussian.UnitSubobjects

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v''
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A] [BraidedCategory A]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C : Type u''} [Category.{v''} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {P : A ⥤ C} [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (s : Relative P) (b : torsionFree (s.r ∘ P.obj) (𝟙_ A))
  (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive] (a : Ideal T)

include s b a in
theorem intact_lift (j : Intact T) {X U : A} (r : UnitObj U)
    (t : Occurs (L.obj X) (L.obj U)) : Occurs (P.obj X) (P.obj U) := by
  have := simple_invertible s.rank (map_unit P s.unit s.tensor r)
  have k : ¬ T U := by
    intro l
    have z := zero_into_unit a j r (𝟙 U) l
    exact id_nonzero (P.obj U) (by rw [← P.map_id,z,P.map_zero])
  refine lift_detected T L P k ?_ t
  intro W f
  constructor
  · intro h
    have i := (SerreClassLocalization.map_eq_zero_iff L T f).mp h
    have z := zero_into_unit a j r (Abelian.image.ι f) i
    have y : f = 0 := (Abelian.image.fac f).symm.trans (by rw [z,comp_zero])
    rw [y,P.map_zero]
  · intro h
    rw [faithful_line s b r f h,L.map_zero]

include s b L a in
theorem intact_obstruction (j : Intact T) : ¬ Presented D := by
  rintro ⟨V,t⟩
  have := Localization.essSurj L T.isoModSerre
  obtain ⟨x,l,c⟩ := misses _ (family (fun n => P.obj (L.objPreimage (V n)))
    s.add s.pos (Arithmetic.value_iso s.add))
  obtain ⟨U,r,k⟩ := s.ranks x l
  obtain ⟨n,h⟩ := t (L.obj U)
  let := SerreClassLocalization.abelian L T
  have z := (Occurs.iso (L.objObjPreimageIso (V n))).trans h
  exact c ⟨n,P.obj U,simple_invertible s.rank (map_unit P s.unit s.tensor r),
    intact_lift s b T L a j r z,k⟩

include s b L a in
theorem necessary_loss (k : Presented D) :
    ∃ (K : A) (i : K ⟶ 𝟙_ A), Mono i ∧ T K ∧ i ≠ 0 := by
  by_contra! z
  exact intact_obstruction s b T L a (fun _ i m t => z _ i m t) k

end Counted
end ReturnComparison.Gaussian
