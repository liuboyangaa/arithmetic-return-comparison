import Gaussian.NativeCompact

/-! A diagram may prescribe an entire embedding up to one compact
family of changes of coordinates. The same change must work on
every element of that domain. Taking the parameter to be Unit
gives literal restrictions, in particular at infinite towers. -/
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

variable {e f : L.Z ≃ₜ* M.Z}
    {a : fieldGroup (original L).datum i ≃ₜ* fieldGroup (original M).datum i}

open Set
variable {ι : Type*} {X : ι → Type*} {Y : ι → Type*}

theorem diagrams [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (x : ∀ i, X i → L.Z) (y : ∀ i, Y i → X i → M.Z)
    (b : ∀ i z, Continuous (fun u => y i u z))
    (v : Shape.Shape M) (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ) :
    (∃ f, Compatible s t φ ψ f ∧ ∀ i, ∃ u, ∀ z, f (x i z) = y i u z) ↔
    ∀ d : Finset ι, ∃ f, Compatible s t φ ψ f ∧ ∀ i ∈ d, ∃ u, ∀ z, f (x i z) = y i u z := by
  have : T2Space M.Z := t.f.toHomeomorph.isEmbedding.t2Space
  let C (i : ι) := {F : L.Z → M.Z | ∃ u, ∀ z, F (x i z) = y i u z}
  have a (i : ι) : IsClosed (C i) := by
    let R (F : L.Z → M.Z) : X i → M.Z := fun z => F (x i z)
    have l : Continuous R := continuous_pi fun z => continuous_apply _
    have k : C i = R ⁻¹' range (y i) := by
      ext F
      exact ⟨fun ⟨u,p⟩ => ⟨u,(funext p).symm⟩,fun ⟨u,p⟩ => ⟨u,congrFun p.symm⟩⟩
    rw [k]
    exact (isCompact_range (continuous_pi (b i))).isClosed.preimage l
  exact closed_tests s t C a v h m n j q

theorem literal {F : ι → Type} [∀ i, Field (F i)] (α : ∀ i, F i →+* Qb)
    (b : ∀ i, fieldGroup (original L).datum (α i) ≃ₜ* fieldGroup (original M).datum (α i))
    (v : Shape.Shape M) (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    (j : CentralKernel.Separated (Der (factor t))) (q : FiniteLaws M ℚ) :
    (∃ f, Compatible s t φ ψ f ∧ ∀ i z, f z.val = (b i z).val) ↔
    ∀ d : Finset ι, ∃ f, Compatible s t φ ψ f ∧ ∀ i ∈ d, ∀ z, f z.val = (b i z).val := by
  simpa only [exists_const] using diagrams s t
    (fun i (z : fieldGroup (original L).datum (α i)) => z.val)
    (fun i (_ : Unit) z => (b i z).val) (fun _ _ => continuous_const) v h m n j q

end WeilDescent.Native
end ReturnComparison.Gaussian
