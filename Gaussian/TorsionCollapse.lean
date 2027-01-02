import Gaussian.LossOfIdeal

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

include s b in
theorem ideal_generic {K : A} (i : K ⟶ 𝟙_ A) [Mono i] (n : i ≠ 0) : IsIso (P.map i) := by
  have := simple_invertible s.rank (map_unit P s.unit s.tensor (base (C := A)))
  exact isIso_of_mono_of_nonzero (fun z => n (faithful_line s b base i z))

include s b L a in
theorem rank_one_loss (k : Presented D) :
    ∃ (K : A) (i : K ⟶ 𝟙_ A), Mono i ∧ T K ∧ s.r (P.obj K) = 1 := by
  obtain ⟨K,i,m,t,n⟩ := necessary_loss s b T L a k
  have := ideal_generic s b i n
  exact ⟨K,i,m,t,(Arithmetic.value_iso s.add (asIso (P.map i) ≪≫ s.unit)).trans s.normalized⟩

include s b L a in
theorem torsion_representatives [P.Monoidal] (k : Presented D) (X : A) :
    ∃ Y, s.r (P.obj Y) = 0 ∧ Nonempty (L.obj X ≅ L.obj Y) := by
  obtain ⟨K,i,m,t,n⟩ := necessary_loss s b T L a k
  have := ideal_generic s b i n
  let f := (i ▷ X) ≫ (λ_ X).hom
  have : IsIso (P.map f) := by
    dsimp only [f]
    rw [P.map_comp,Functor.Monoidal.map_whiskerRight]
    infer_instance
  have q : IsZero (P.obj (cokernel f)) :=
    (isZero_cokernel_of_epi (P.map f)).of_iso (PreservesCokernel.iso P f)
  have j : T.isoModSerre (cokernel.π f) := by
    rw [T.isoModSerre_iff_of_epi]
    exact T.prop_of_epi (Abelian.factorThruImage f) (a t X)
  have := Localization.inverts L T.isoModSerre _ j
  exact ⟨_,Arithmetic.vacuous s.add _ ((IsZero.iff_id_eq_zero _).mp q),
    ⟨asIso (L.map (cokernel.π f))⟩⟩

end Counted
end ReturnComparison.Gaussian
