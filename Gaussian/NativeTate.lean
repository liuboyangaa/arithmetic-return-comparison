import Gaussian.NativeDensity

/-! The projective lifting condition descends along a retraction.
In particular it descends from a native group to its compact factor. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}

open GeneralLinearForms.Unique (componentMapKernel)
variable (s : Shape.Splitting L)

open GeneralLinearForms.Unique (Lifts pre)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts)

theorem tate_retract {Z : Type} [Group Z] [TopologicalSpace Z] (r : Z →ₜ* A) (j : A →ₜ* Z)
    (m : ∀ x, r (j x) = x) (k : TateLifts Z) : Lifts A := by
  intro H n f a
  let U := pre r H
  let q : U →ₜ* H := ⟨(r.toMonoidHom.comp U.subtype).codRestrict H (fun z => z.2),
    (r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let l : H →ₜ* U := ⟨(j.toMonoidHom.comp H.subtype).codRestrict U
    (fun z => show r (j z.val) ∈ H by rw [m];exact z.property),
    (j.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ρ,b⟩ := k U n (f.comp q) (a.preimage r.continuous)
  exact ⟨ρ.comp l, fun z => (b (l z)).trans (congrArg f (Subtype.ext (m z.val)))⟩

theorem tate_separates (k : TateLifts L.Z) : CentralKernel.Separated (Der (factor s)) := by
  apply CentralKernel.separated_of_lifts
  let r : L.Z →ₜ* (factor s) := ⟨(MonoidHom.snd _ _).comp s.f.toMonoidHom,s.f.continuous.snd⟩
  refine tate_retract r (intoCompact s.f) (fun x => ?_) k
  change (s.f (s.f.symm (1,x))).2 = x
  rw [s.f.apply_symm_apply]

end WeilDescent.Native

end ReturnComparison.Gaussian
