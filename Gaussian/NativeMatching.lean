import Gaussian.NativeSpectrum

/-! No identification between the two notions of isobaric data is
needed. Both original groups have exactly the same observations. -/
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

theorem native_range (a : Unramified K) (r : FiniteLaws L K) (t : FiniteLaws M K)
    (i : K →+* Qb) :
    ((recording (original L).datum i).rangeS : Set (Values i)) ⊆
      ((recording (original M).datum i).rangeS : Set (Values i)) := by
  rintro _ ⟨f,rfl⟩
  obtain ⟨P,u⟩ := records_native r (f := f)
  obtain ⟨g,w⟩ := native_records t i P
  refine ⟨g,Eq.symm (recordings_eq.mpr ?_)⟩
  exact (native_uniform a r t u w).mono fun _ b s h =>
    b s h _ _ (s.prime_choice _) (s.prime_choice _)

theorem native_matching (a : Foundations ℚ) (r : FiniteLaws L ℚ) (t : FiniteLaws M ℚ) :
    ∃! e : Matching (original L).datum (original M).datum baseQ, Parameters.Preserves e :=
  observation_unique (native_injective a r) (native_injective a t)
    (Set.Subset.antisymm (native_range (unramified a) r t baseQ)
      (native_range (unramified a) t r baseQ))

end WeilDescent.Native
end ReturnComparison.Gaussian
