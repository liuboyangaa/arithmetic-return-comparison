import Gaussian.TensorIdealQuotients

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v''
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A] [BraidedCategory A]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {C : Type u''} [Category.{v''} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {V U : A}

def Intact (T : ObjectProperty A) : Prop :=
  ∀ ⦃K : A⦄ (i : K ⟶ 𝟙_ A) [Mono i], T K → i = 0

theorem zero_into_unit {T : ObjectProperty A} (a : Ideal T) (b : Intact T) (r : UnitObj U)
    (i : V ⟶ U) [Mono i] (h : T V) : i = 0 := by
  obtain ⟨Y,⟨e⟩⟩ := r
  let j := β_ Y U ≪≫ e
  have := Grading.right_mono j i
  have z := b ((i ▷ Y) ≫ e.hom) (a h Y)
  by_contra n
  exact Grading.right_nonzero j i n ((cancel_mono e.hom).mp (z.trans zero_comp.symm))

variable {P : A ⥤ C} (s : Relative P)

omit [BraidedCategory A] [Abelian A] in
include s in
theorem generic_ideal_rule : Ideal P.kernel := by
  intro X h Y
  have z : s.r (P.obj X) = 0 := Arithmetic.vacuous s.add _ ((IsZero.iff_id_eq_zero _).mp h)
  change IsZero (P.obj (X ⊗ Y))
  rw [IsZero.iff_id_eq_zero,← (laws s.rank).zero]
  change s.r (P.obj (X ⊗ Y)) = 0
  rw [Arithmetic.value_iso s.add (s.tensor X Y),s.mul,z,zero_mul]

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P]

include s in
theorem faithful_line (b : torsionFree (s.r ∘ P.obj) (𝟙_ A)) (r : UnitObj U)
    (f : V ⟶ U) (h : P.map f = 0) : f = 0 := by
  have k : Intact P.kernel := by
    intro K i m t
    have z := b i (Arithmetic.vacuous s.add _ ((IsZero.iff_id_eq_zero _).mp t))
    rw [← Category.id_comp i,z,zero_comp]
  have j : P.kernel (Abelian.image f) := by
    change IsZero (P.obj (Abelian.image f))
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_epi (P.map (Abelian.factorThruImage f))).mp
    apply (cancel_mono (P.map (Abelian.image.ι f))).mp
    rw [Category.comp_id,comp_zero,zero_comp,← P.map_comp,Abelian.image.fac,h]
  have z := zero_into_unit (generic_ideal_rule s) k r (Abelian.image.ι f) j
  exact (Abelian.image.fac f).symm.trans (by rw [z,comp_zero])

end Counted
end ReturnComparison.Gaussian
