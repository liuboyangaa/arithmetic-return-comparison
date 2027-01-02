import Gaussian.QuotientCompact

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
variable (v : Shape.Shape M) (h : W.IsWeil) (n : W.IsQuotient M ψ)
variable [(defect ψ).Normal]
variable [(defect φ).Normal] {e f : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ}

open Set
variable (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)

variable {ι : Type*} {X : ι → Type*} {Y : ι → Type*}

include v h n a r q in
theorem diagrams (u : Shape.Shape L) (m : W.IsQuotient L φ)
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (x : ∀ i, X i → L.Z ⧸ defect φ) (y : ∀ i, Y i → X i → M.Z ⧸ defect ψ)
    (b : ∀ i z, Continuous (fun p => y i p z)) :
    (∃ f, Full φ ψ f ∧ ∀ i, ∃ t, ∀ z, f (x i z) = y i t z) ↔
    ∀ d : Finset ι, ∃ f, Checked φ ψ f ∧ ∀ i ∈ d, ∃ t, ∀ z, f (x i z) = y i t z := by
  have : IsClosed (defect ψ : Set M.Z) := defect_closed ψ
  have : T2Space (M.Z ⧸ defect ψ) := inferInstance
  let C (i : ι) := {F : (L.Z ⧸ defect φ) → (M.Z ⧸ defect ψ) | ∃ u, ∀ z, F (x i z) = y i u z}
  have cl (i : ι) : IsClosed (C i) := by
    let R (F : (L.Z ⧸ defect φ) → (M.Z ⧸ defect ψ)) : X i → (M.Z ⧸ defect ψ) := fun z => F (x i z)
    have l : Continuous R := continuous_pi fun z => continuous_apply _
    have k : C i = R ⁻¹' range (y i) := by
      ext F
      exact ⟨fun ⟨u,p⟩ => ⟨u,(funext p).symm⟩,fun ⟨u,p⟩ => ⟨u,congrFun p.symm⟩⟩
    rw [k]
    exact (isCompact_range (continuous_pi (b i))).isClosed.preimage l
  simp_rw [test_iff v h n a r q u m]
  exact closed v h n a r q C cl

end Reduction
end ReturnComparison.Gaussian
