import Gaussian.PrimeCoset
import Gaussian.OpenFixedField

/-! Pull the idèle class relation back to the compact group.
The lifted Weil element may have a nonzero time coordinate. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal componentMapKernel)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ Qbar)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Topology Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W}

variable {V : Subgroup A} {g : A} {r : ℕ}

omit [NumberField K] in
theorem in_section (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (x : A) :
    φ (sec S x) ∈ W.sub i ↔ x ∈ V := by rw [j,sec_val]

theorem powers_killed (q : Surjective φ)
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (η : V →ₜ* Circle)
    (d : ∀ v x : V, x.1 = (g * v) ^ r → η x = 1)
    (m : ∀ v ∈ V, (g*v)^r ∈ V)
    (χ : Ideles.Class K →ₜ* Circle)
    (l : ∀ z (x : V), (S.f z).2 = x.val → χ (W.artin i (φ z)) = η x) :
    ∀ v ∈ W.sub i, χ (W.artin i ((φ (sec S g)*v)^r)) = 1 := by
  intro v k
  obtain ⟨z,rfl⟩ := q v
  have u := (j z).mp k
  let x : V := ⟨_,m _ u⟩
  rw [← map_mul,← map_pow]
  exact (l _ x (by
    change compactPart S ((sec S g*z)^r) = _
    rw [map_pow,map_mul]
    change ((S.f (sec S g)).2 * (S.f z).2)^r = x.val
    rw [sec_val])).trans
    (d ⟨_,u⟩ x rfl)

theorem section_char (h : W.IsWeil)
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (ψ : Ideles.Class K →ₜ* Circle) :
    ∃ ξ : V →ₜ* Circle, ∀ v : V, ξ v = ψ (W.artin i (φ (sec S v.val))) := by
  let f := (sec S).comp (GeneralLinearForms.Unique.incl V)
  let b : V →ₜ* above (D := D) φ i :=
    ⟨f.toMonoidHom.codRestrict _ (fun v => (in_section S j v).mpr v.2),f.continuous.subtype_mk _⟩
  exact ⟨ψ.comp ((toClass (D := D) h φ i).comp b),fun _ => rfl⟩

end WeilDescent

end ReturnComparison.Gaussian
