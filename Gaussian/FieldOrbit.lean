import Gaussian.SingleField

/-! Extension and classification of single-field maps. Unlike the
existence step, this part needs no compatibility with local charts,
no surjectivity of either projection and no source splitting. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z} {w : A ≃ₜ* B}

def InducedBy (e : fieldGroup D i ≃ₜ* fieldGroup D' i) (f : D.Z ≃ₜ* D'.Z) : Prop :=
  ∀ z : fieldGroup D i, (e z).val = f z.val

def GlobalLift (φ : D.Z →ₜ* W.W) (φ' : D'.Z →ₜ* W.W)
    (e : fieldGroup D i ≃ₜ* fieldGroup D' i) (f : D.Z ≃ₜ* D'.Z) : Prop :=
  InducedBy e f ∧ (∀ z, φ' (f z) = φ z) ∧ RationalComparison D D' f

theorem lift_inner (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (c : RationalComparison D D' f) (p : ∀ z, φ' (f z) = φ z)
    {y : D'.Z} (u : φ' y = 1) :
    ∃ g : D.Z ≃ₜ* D'.Z, RationalComparison D D' g ∧ (∀ z, φ' (g z) = φ z) ∧
      ∀ z, g z = y * f z * y⁻¹ := by
  obtain ⟨x,rfl⟩ := f.surjective y
  have v : D.gal x = 1 := by rw [← c.lies,← t,u,map_one]
  refine ⟨adjust f x,correct_rational c v,fun z => ?_,fun z => ?_⟩
  · rw [adjust_apply,map_mul f,map_mul f,map_inv f,map_mul,map_mul,map_inv,u,p,
      one_mul,inv_one,mul_one]
  · rw [adjust_apply,map_mul,map_mul,map_inv]

theorem field_orbit (h : W.IsWeil)
    (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws i) (k' : D'.Laws i)
    (c : RationalComparison D D' f) (p : ∀ z, φ' (f z) = φ z) :
    ExactOn φ φ' e ∧ FieldLabels T e ↔
      ∃ y, φ' y = 1 ∧ ∀ z : fieldGroup D i, (e z).val = y * f z.val * y⁻¹ := by
  constructor
  · rintro ⟨a,m⟩
    let g := restrictTo f c.lies i
    have q : ExactOn φ φ' g := fun z => p _
    have n : FieldLabels T g :=
      field_labels_of_global T (of_laws k) (of_laws k') c (fun _ => rfl)
    exact single_field_unique T h t l o b j k k' q a n m
  · rintro ⟨y,u,r⟩
    obtain ⟨g,q,s,d⟩ := lift_inner t c p u
    have v : InducedBy e g := fun z => (r z).trans (d z.val).symm
    exact ⟨fun z => by rw [v z,s],field_labels_of_global T (of_laws k) (of_laws k') q v⟩

end WeilDescent

end ReturnComparison.Gaussian
