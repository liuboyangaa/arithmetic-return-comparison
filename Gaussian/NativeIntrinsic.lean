import Gaussian.RationalDescent
import PinnedUnits.Infinity

/-! Specialize the Schinzel reduction to our independently proved
power criterion. The shape alone supplies the density used here. -/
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


open GeneralLinearForms.Unique (St_weil s_weil s_crit schinzel_of_power)
open Arithmetic
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}

theorem shape_weil (u : Shape.Shape L) : St_weil :=
  s_weil (s_crit (schinzel_of_power (power_of_density (original_dense u))))

theorem compare_finite (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) :
    ∃ e : L.Z ≃ₜ* M.Z, (∀ z, ψ (e z) = φ z) ∧ (∀ z, M.gal (e z) = L.gal z) ∧
      (∀ z, (t.f (e z)).1 = (s.f z).1) ∧
      (∀ P : Isobaric ℚ, ∀ z, M.χ baseQ P (e z) = L.χ baseQ P z) ∧ AllNative L M e := by
  obtain ⟨w,_,C,b⟩ := native_exact s t a r q u v h m n (shape_weil u) j
  refine ⟨(splitClock s).lift (splitClock t) w,b,C.lies,fun z => ?_,?_,?_⟩
  · exact congrArg Prod.fst ((splitClock s).lifted (splitClock t) w z)
  · exact native_labels C (unramified a) r q baseQ
  · exact fun _ _ _ f k l => native_labels C f k l

end WeilDescent.Native
end ReturnComparison.Gaussian
