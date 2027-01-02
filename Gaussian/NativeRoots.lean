import Gaussian.NativeRecords

/-! The native test spectrum is the conjugate of the original
positive-power spectrum. Only cofinite unramifiedness is used here. -/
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

def Unramified (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ P : Isobaric K, ∀ᶠ v in cofinite, Satake P v (P.roots v)

theorem unramified (h : Foundations K) : Unramified K := by
  intro P
  induction P using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun _ => ⟨by simp [Isobaric.conductor],rfl⟩
  | cons π P ih =>
    filter_upwards [(h.invariants π).unramified,ih] with v b c
    exact ⟨by simp [Isobaric.conductor,b.1,show (P.map (·.conductor v)).sum = 0 from c.1],rfl⟩

theorem native_uniform (a : Unramified K) (r : FiniteLaws L K) (t : FiniteLaws M K)
    {f : positive (fieldGroup (original L).datum i)} {g : positive (fieldGroup (original M).datum i)}
    (u : Records L i P f) (w : Records M i P g) : UniformLifts f g := by
  filter_upwards [Maass.Legs.eventually_primesAbove.mpr (a P)] with p l s z x y b c
  have k := l _ (show s.v ∈ Maass.Legs.primesAbove K p by rw [← z]; exact s.above)
  exact (native_value r u b k).trans (native_value t w c k).symm

theorem native_spherical (a : Unramified K) (r : FiniteLaws L K)
    {ρ : (original L).datum.Z → LocalLanglandsTheory.Mat n}
    (m : (original L).datum.IsRep i ρ) (u : Records L i P (of_matrices m)) :
    Spherical (original L).datum i ρ (fun v => (P.roots v).map conj) := by
  filter_upwards [a P] with v l p x σ j c w
  have d := native_value r u (s := of_weil w c) (x := x) rfl l
  change (ρ _).trace = conj (powerSum j (P.roots v)) at d
  refine d.trans ?_
  simp only [powerSum, map_multiset_sum,Multiset.map_map,Function.comp_def,map_pow]

end WeilDescent.Native
end ReturnComparison.Gaussian
