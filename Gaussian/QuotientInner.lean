import Gaussian.QuotientCentered

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open WeilDescent WeilDescent.Native
open GeneralLinearForms.Unique (CentralIsogenyKernel Adapted)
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
    {L M : Langlands} {A B : Cpt} {p : Nat.Primes} {d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


open GeneralLinearForms.Unique (componentMapKernel Over)
open OpenGroups
variable (v : Shape.Shape M) (h : W.IsWeil) (n : W.IsQuotient M ψ) [(flat t).Normal]

open GaussianFoundations.Zeros (URep)
theorem recover_class (G : Cpt) {x y : G}
    (p : ∀ ρ : URep (Flow.prod G), ρ.Irreducible →
      ρ.char (Flow.inr G x) = ρ.char (Flow.inr G y)) : IsConj x y :=
  compact_classes p

variable {a : fieldGroup (reduced t v h n).datum i ≃ₜ* fieldGroup (reduced t v h n).datum i}

theorem quotient_inner (q : FiniteLaws M K)
    (p : ∀ z, reducedWeil t v h n (a z).val = reducedWeil t v h n z.val)
    (w : ∀ P, Descends ψ i P → ∀ x y : fieldGroup (original M).datum i,
      a ((reduced t v h n).field i x) = (reduced t v h n).field i y →
      M.χ i P x.val = M.χ i P y.val) :
    ∃ y : M.Z, ψ y = 1 ∧ ∀ z, (a z).val =
      (reduced t v h n).π y * z.val * ((reduced t v h n).π y)⁻¹ := by
  let R := reduced t v h n
  let T := barClock t v h n
  have l (z) : IsConj (atCompact T i z) (atCompact T i (a z)) := by
    apply recover_class (WeilDescent.slice T i)
    intro ρ _
    obtain ⟨P,k,d⟩ := quotient_centered (B := compactQuotient t) R T q ρ
    obtain ⟨x,rfl⟩ := R.onto_field i z
    obtain ⟨y,e⟩ := R.onto_field i (a (R.field i x))
    rw [← e]
    exact (d x).symm.trans ((w P ((descends_iff t v h n).mpr k) x y e.symm).trans (d y))
  obtain ⟨d,f,c⟩ := field_inner_one T (quotient_over t v h n) (quotient_hilbert t v h n)
    (quotient_separated t v h n) (quotient_gal t v h n) (quotient_below t v h n) p l
  obtain ⟨y,e⟩ := R.surj (sec T d)
  refine ⟨y,?_,fun z => ?_⟩
  · refine (factor_value (splitClock t) (flat t) (invisible t v h n) ψ (kills t v h n) y).symm.trans ?_
    exact (congrArg (reducedWeil t v h n) e).trans
      (derived_kernel T (quotient_over t v h n) h (quotient_gal t v h n) f)
  · rw [c,← e]

end Reduction
end ReturnComparison.Gaussian
