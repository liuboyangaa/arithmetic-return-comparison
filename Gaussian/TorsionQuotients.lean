import Gaussian.RelativeSystem

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {A : Type u'} [Category.{v'} A] [Abelian A] [MonoidalCategory A]
  {D : Type u''} [Category.{v''} D]
  {P : A ⥤ C} (s : Relative P)

omit [Abelian A] in
include s in
theorem intermediate (L : A ⥤ D) (F : D ⥤ C)
    [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (e : L ⋙ F ≅ P) : ¬ Presented D := by
  intro b
  obtain ⟨t,j,k⟩ := misses _ (scarce b F s.rank)
  obtain ⟨X,i,r⟩ := s.ranks t j
  exact k ⟨L.obj X,P.obj X,map_unit P s.unit s.tensor i,Occurs.iso (e.app X),r⟩

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P]

omit [Abelian A] [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
theorem rank_kernel : Serre.null (s.r ∘ P.obj) = P.kernel := by
  ext X
  exact (laws s.rank).zero (P.obj X) |>.trans (IsZero.iff_id_eq_zero _).symm

variable [Preadditive D] (T : ObjectProperty A) [T.IsSerreClass]
  (L : A ⥤ D) [L.IsLocalization T.isoModSerre] [L.Additive]

include s L in
theorem torsion_quotient (h : T ≤ Serre.null (s.r ∘ P.obj)) :
    ¬ Presented D := by
  have b : T.isoModSerre.IsInvertedBy P :=
    (T.isoModSerre_isInvertedBy_iff P).mpr (h.trans_eq (rank_kernel s))
  let F := Localization.lift P b L
  let e : L ⋙ F ≅ P := Localization.fac P b L
  have := (SerreClassLocalization.preservesFiniteLimits_comp_iff L T F).mp
    (preservesFiniteLimits_of_natIso e.symm)
  have := (SerreClassLocalization.preservesFiniteColimits_comp_iff L T F).mp
    (preservesFiniteColimits_of_natIso e.symm)
  exact intermediate s L F e

end Counted
end ReturnComparison.Gaussian
