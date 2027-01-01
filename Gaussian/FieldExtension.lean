import Gaussian.FieldOrbit

/-! The extension theorem for one field with arbitrary embedding.
The output preserves the entire family of label relations in both
directions under the respective correspondence laws. -/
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

def AllLabels (D D' : Datum) (f : D.Z ≃ₜ* D'.Z) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
    Correspondence D j → Correspondence D' j →
      ∀ (n : ℕ) (ρ : D'.Z → LocalLanglandsTheory.Mat n)
        (Y : RamanujanSelberg.RealIsobaricSum E),
      D'.Attached j ρ Y ↔ D.Attached j (ρ ∘ f) Y

theorem global_labels (c : RationalComparison D D' f) : AllLabels D D' f :=
  fun _ _ _ _ h k _ _ _ => c.same_attached h k

theorem extensions_iff (h : W.IsWeil)
    (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws i) (k' : D'.Laws i)
    (c : RationalComparison D D' f) (p : ∀ z, φ' (f z) = φ z) :
    ExactOn φ φ' e ∧ FieldLabels T e ↔
      ∃ g : D.Z ≃ₜ* D'.Z, InducedBy e g ∧ (∀ z, φ' (g z) = φ z) ∧ AllLabels D D' g := by
  constructor
  · intro u
    obtain ⟨y,m,r⟩ := (field_orbit T h t l o b j k k' c p).mp u
    obtain ⟨g,q,s,d⟩ := lift_inner t c p m
    exact ⟨g,fun z => (r z).trans (d _).symm,s,global_labels q⟩
  · rintro ⟨g,u,v,w⟩
    refine ⟨fun z => by rw [u z,v],fun ρ _ Y m => ?_⟩
    refine ⟨_,(w K i (of_laws k) (of_laws k') _ _ Y).mp m,fun z => ?_⟩
    rw [comp_apply,← u z,local_val]

theorem extends_with_time (h : W.IsWeil)
    (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws i) (k' : D'.Laws i)
    (c : RationalComparison D D' (S.lift T w)) (p : ∀ z, φ' (S.lift T w z) = φ z)
    (u : ExactOn φ φ' e) (r : FieldLabels T e) :
    ∃ v : A ≃ₜ* B, GlobalLift φ φ' e (S.lift T v) ∧ AllLabels D D' (S.lift T v) := by
  obtain ⟨y,m,s⟩ := (field_orbit T h t l o b j k k' c p).mp ⟨u,r⟩
  obtain ⟨x,rfl⟩ := (S.lift T w).surjective y
  have z : D.gal x = 1 := by rw [← c.lies,← t,m,map_one]
  have a : adjust (S.lift T w) x = S.lift T (adjust w (S.f x).2) := by
    ext g
    rw [adjust_apply,lift_adjust]
  refine ⟨adjust w (S.f x).2,?_⟩
  rw [← a]
  have C := correct_rational c z
  refine ⟨⟨fun v => ?_,fun v => ?_,C⟩,global_labels C⟩
  · rw [s,adjust_apply,map_mul,map_mul,map_inv]
  · rw [adjust_apply,map_mul (S.lift T w),map_mul (S.lift T w),map_inv (S.lift T w),
      map_mul,map_mul,map_inv,m,p,one_mul,inv_one,mul_one]

end WeilDescent

end ReturnComparison.Gaussian
