import Gaussian.CountablePresentation
import Mathlib.CategoryTheory.ExtremalEpi

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits
universe u v u' v'
variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
variable (J : B ⥤ A)

def Covers : Prop := ∀ X, ∃ (Y : B) (p : J.obj Y ⟶ X), Epi p

def Hereditary : Prop :=
  ∀ {X Y} (i : X ⟶ J.obj Y) [Mono i], ∃ Z, Nonempty (J.obj Z ≅ X)

def ExtremalPresentation (B : Type u') [Category.{v'} B] : Prop :=
  ∃ U : ℕ → B, ∀ X, ∃ (n : ℕ) (W : B) (i : W ⟶ U n) (p : W ⟶ X), Mono i ∧ ExtremalEpi p

variable [J.Full] [J.Faithful] {X Y : B}

theorem covered_mono (c : Covers J) (i : X ⟶ Y) [Mono i] : Mono (J.map i) := by
  constructor
  intro T f g h
  obtain ⟨W,q,eq⟩ := c T
  apply (cancel_epi q).mp
  have m : J.preimage (q ≫ f) ≫ i = J.preimage (q ≫ g) ≫ i := by
    apply J.map_injective
    simp only [Functor.map_comp,Functor.map_preimage,Category.assoc,h]
  simpa only [Functor.map_preimage] using J.congr_map ((cancel_mono i).mp m)

variable [Abelian A]

theorem reflect_extremal (c : Covers J) (p : X ⟶ Y) (h : Epi (J.map p)) :
    ExtremalEpi p := by
  refine { toEpi := J.epi_of_epi_map h, isIso := ?_ }
  intro Z a b e j
  have := covered_mono J c b
  have := epi_of_epi_fac ((J.map_comp a b).symm.trans (J.congr_map e))
  have := isIso_of_mono_of_epi (J.map b)
  exact isIso_of_reflects_iso b J

theorem to_epi (s : Hereditary J) (p : X ⟶ Y) [ExtremalEpi p] : Epi (J.map p) := by
  let i := image.ι (J.map p)
  obtain ⟨Z,⟨e⟩⟩ := s i
  let a := J.preimage (factorThruImage (J.map p) ≫ e.inv)
  let b := J.preimage (e.hom ≫ i)
  have t : a ≫ b = p := by
    apply J.map_injective
    simp [a,b,i]
  have : Mono b := J.mono_of_mono_map (by rw [show J.map b = _ from J.map_preimage _];infer_instance)
  have := ExtremalEpi.isIso p a b t
  rw [← t,J.map_comp]
  have : Epi (J.map a) := by rw [show J.map a = _ from J.map_preimage _];infer_instance
  infer_instance

end Counted
end ReturnComparison.Gaussian
