import Gaussian.QuotientSeparated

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

variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  (R : Map (original M).datum U) (T : Parameters.Clock R.datum B)

theorem quotient_centered (q : FiniteLaws M K)
    (ρ : URep (Flow.prod (WeilDescent.slice T i))) :
    ∃ P, Silent R i P ∧
      ∀ z : fieldGroup (original M).datum i,
        M.χ i P z.val = ρ.char (Flow.inr _ (atCompact T i (R.field i z))) := by
  have u := R.pull (local_rep T ρ)
  obtain ⟨P,b⟩ := records_native q (f := of_matrices u)
  have e (z : fieldGroup (original M).datum i) :
      M.χ i P z.val = (localCentered T ρ (R.π z.val)).trace := (b z).symm
  refine ⟨P,?_,fun z => ?_⟩
  · intro y k
    have a : y ∈ fieldGroup (original M).datum i :=
      (R.subgroup i _).mp (show R.π y ∈ fieldGroup R.datum i from
        (show R.π y = 1 from k).symm ▸ (fieldGroup R.datum i).one_mem)
    refine (e ⟨y,a⟩).trans (Eq.trans ?_ (e 1).symm)
    change (localCentered T ρ (R.π y)).trace = (localCentered T ρ (R.π 1)).trace
    rw [show R.π y = 1 from k,map_one]
  · rw [local_trace,← local_val]
    exact e z

end Reduction
end ReturnComparison.Gaussian
