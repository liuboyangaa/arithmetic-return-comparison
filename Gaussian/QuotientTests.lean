import Gaussian.QuotientOrbit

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

def Checked (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    [(defect φ).Normal] [(defect ψ).Normal] (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) : Prop :=
  (∀ z, toWeil ψ (e z) = toWeil φ z) ∧
  ∀ P, Descends ψ baseQ P → Reads φ ψ e baseQ P

def Full (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    [(defect φ).Normal] [(defect ψ).Normal] (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) : Prop :=
  (∀ z, toWeil ψ (e z) = toWeil φ z) ∧ Catalogue φ ψ e

include v h n in
theorem one_orbit (q : FiniteLaws M ℚ) (c : Checked φ ψ e) (d : Checked φ ψ f) :
    ∃ y : M.Z, ψ y = 1 ∧ ∀ z, f z = projectDefect ψ y * e z * (projectDefect ψ y)⁻¹ := by
  obtain ⟨t⟩ := v.split
  let g := e.symm.trans f
  have k (z) : g (e z) = f z := by simp [g]
  have b (z) : toWeil ψ (g z) = toWeil ψ z := by
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [k,d.1,c.1]
  have w (P) (u : Descends ψ baseQ P) : Reads ψ ψ g baseQ P := by
    intro x y a
    obtain ⟨z,l⟩ := e.surjective (projectDefect ψ x)
    obtain ⟨p,rfl⟩ := projects φ z
    exact (c.2 P u p x l).symm.trans (d.2 P u p y
      ((k _).symm.trans ((congrArg g l).trans a)))
  obtain ⟨y,l,r⟩ := kernel_orbit t v h n q b w
  exact ⟨y,l,fun z => (k z).symm.trans (r (e z))⟩

theorem screen (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (c : Full φ ψ e) : Checked φ ψ e := by
  refine ⟨c.1,fun P u => ?_⟩
  have k := c.2 ℚ (unramified a) r q baseQ P
  exact k.2.mpr (k.1.mpr u)

end Reduction
end ReturnComparison.Gaussian
