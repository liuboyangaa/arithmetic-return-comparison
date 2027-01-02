import Gaussian.JointOnePlace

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


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}

open MixedMoments
open GeneralLinearForms.Unique (IsUnitaryRepCharacter Alike)

open JointDiagrams
variable {F : L.Z → M.Z}


theorem place_by_place (v : Shape.Shape M) (h : W.IsWeil)
    (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ) :
    (∃ e, Compatible s t φ ψ e ∧ ∃ z, LocalAt e z ∧ ∀ i, ψ (z i) = 1) ↔
      ∀ i, PlaceSamples s t φ ψ i := by
  constructor
  · rintro ⟨e,c,z,b,o⟩ i d
    exact ⟨e,c,z i,o i,fun l _ w => w ▸ sample_places.mp b l⟩
  intro k
  obtain ⟨e,c,_⟩ := k none ∅
  choose z o b using fun i => at_one_place s t v h m n j q c i (k i)
  exact ⟨e,c,z,sample_places.mpr (fun l => b _ l rfl),o⟩

theorem single_bad_place (v : Shape.Shape M) (h : W.IsWeil)
    (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ) :
    (¬ ∃ e, Compatible s t φ ψ e ∧ ∃ z, LocalAt e z ∧ ∀ i, ψ (z i) = 1) ↔
      ∃ i, ∃ d : Finset Args, ∀ e, Compatible s t φ ψ e → ∀ z, ψ z = 1 → ∃ l ∈ d,
        tag l = i ∧ e (input L l) ≠ z * input M l * z⁻¹ := by
  rw [place_by_place s t v h m n j q]
  unfold PlaceSamples
  push Not
  rfl

end WeilDescent.Native
end ReturnComparison.Gaussian
