import Gaussian.NativeRoots

/-! Rational data purely from the original finite laws and
Foundations over Q. The rank condition on the test spectrum
is read back from all powers including zero. -/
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

open GaussianFoundations.Theta (ratPrimes pnorm_rat)

def CompleteTests (D : LocalLanglandsTheory.Datum) : Prop :=
  Injective (recording D baseQ) ∧ ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n), D.IsRep baseQ ρ →
    ∃ a, Spherical D baseQ ρ a

theorem rational_place_surj (v : Pl ℚ) : ∃ p, placeQ p = v := by
  have j : (pnorm v).Prime := pnorm_rat v ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
  obtain ⟨p,e⟩ := ratPrimes.surjective ⟨v,j⟩
  exact ⟨p,congrArg Subtype.val e⟩

theorem native_injective (a : Foundations ℚ) (r : FiniteLaws L ℚ) :
    Injective (recording (original L).datum baseQ) := by
  intro f g e
  obtain ⟨P,u⟩ := records_native r (f := f)
  obtain ⟨Q,w⟩ := records_native r (f := g)
  have t : P = Q := by
    apply a.unique
    filter_upwards [unramified a P,unramified a Q,values_eq.mp e] with v h k l
    obtain ⟨p,rfl⟩ := rational_place_surj v
    obtain ⟨s,_,j,d⟩ := one_test (original L).datum p
    rw [← j] at h k ⊢
    apply GaussianFoundations.Motives.Arithmetic.eq_of_power_sums
    intro m
    have x := (native_value r u ((s.power m).prime_choice _) h).symm.trans
      ((l (s.power m) j).trans (native_value r w ((s.power m).prime_choice _) k))
    simp only [Test.power,d,mul_one] at x
    exact (starRingEnd ℂ).injective x
  subst Q
  exact Subtype.ext (funext fun z => (u z).trans (w z).symm)

theorem native_complete (a : Foundations ℚ) (r : FiniteLaws L ℚ) :
    CompleteTests (original L).datum := by
  refine ⟨native_injective a r,fun n ρ t => ?_⟩
  obtain ⟨_,u⟩ := records_native r (f := of_matrices t)
  exact ⟨_,native_spherical (unramified a) r t u⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
