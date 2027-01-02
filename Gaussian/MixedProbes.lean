import Gaussian.RationalRigidity
import Gaussian.MixedEquivalence

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter
open GaussianFoundations.Motives (GalQ)
open Parameters
open scoped Classical
variable {A B : Cpt} {P : Type} {F : P → A → Prop} {G : P → B → Prop}
    {π : A →ₜ* GalQ} {ρ : B →ₜ* GalQ}

structure Probe (F : P → A → Prop) (G : P → B → Prop) where
  left : A → ℂ
  right : B → ℂ
  left_char : IsUnitaryRepCharacter left
  right_char : IsUnitaryRepCharacter right
  twin : SameFrobeniusEigenvalues F G left right

def Spectra (F : P → A → Prop) (G : P → B → Prop) : Prop :=
  Mixed F G (Probe.left (F := F) (G := G)) Probe.right

theorem continuous_char {f : A → ℂ} (u : IsUnitaryRepCharacter f) : Continuous f := by
  obtain ⟨_,a,rfl⟩ := u
  exact a.continuous.subtype_val.matrix_trace

theorem char_invariant {f : A → ℂ} (u : IsUnitaryRepCharacter f) (y z : A) :
    f (z * y * z⁻¹) = f y := by
  obtain ⟨_,a,rfl⟩ := u
  refine (Parameters.Clock.tr_eq (x := a y) (y := a (z * y * z⁻¹)) ?_).symm
  refine isConj_iff.mpr ⟨a z,?_⟩
  rw [map_mul,map_inv,map_mul]

theorem detect_left (a : Alike F G) : Detects (Probe.left (F := F) (G := G)) := by
  intro x k
  apply isConj_one_left.mp
  apply (s_char A).2.2.1
  intro f l
  obtain ⟨g,u,t⟩ := a.1.2 f l
  exact k ⟨f,g,l,u,t⟩

theorem detect_right (a : Alike F G) : Detects (Probe.right (F := F) (G := G)) := by
  intro y k
  apply isConj_one_left.mp
  apply (s_char B).2.2.1
  intro g u
  obtain ⟨f,l,t⟩ := a.2.2 g u
  have h : SameFrobeniusEigenvalues F G f g :=
    t.mono fun _ w _ _ i j m => (w _ _ j i m).symm
  exact k ⟨f,g,l,u,h⟩

theorem rich (a : Cheb F) : Rich F := fun O o i => frequently_cofinite_iff_infinite.mp (a.2 O o i)

end MixedMoments
end ReturnComparison.Gaussian
