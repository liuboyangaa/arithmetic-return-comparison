import Gaussian.MaximalQuotient
import Gaussian.OpenQuotient
import Gaussian.ReducedCriterion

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
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


def Descends (φ : L.Z →ₜ* W.W) (i : K →+* Qb) (P : Isobaric K) : Prop :=
  ∀ x ∈ defect φ, L.χ i P x = L.χ i P 1

theorem descends_iff (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ)
    [(flat s).Normal] :
    Descends φ i P ↔ Silent (reduced s u h m) i P := by
  unfold Descends
  rw [defect_eq s u h m]
  rfl

variable [(defect φ).Normal] [(defect ψ).Normal]

theorem present (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ)
    [(flat s).Normal] :
    ∃ e : L.Z ⧸ defect φ ≃ₜ* (reduced s u h m).datum.Z,
      ∀ x : L.Z, e (projectDefect φ x) = (reduced s u h m).π x := by
  let q : L.Z →ₜ* (reduced s u h m).datum.Z := (reduced s u h m).π
  have b : Surjective q := (reduced s u h m).surj
  have c : IsOpenMap q := project_open (splitClock s) (flat s)
  exact by_kernel q b c (defect φ) (defect_eq s u h m)

def Paired (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    [(defect φ).Normal] [(defect ψ).Normal]
    (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) (x : L.Z) (y : M.Z) : Prop :=
  e (projectDefect φ x) = projectDefect ψ y

def Reads (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    [(defect φ).Normal] [(defect ψ).Normal]
    (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) (i : K →+* Qb) (P : Isobaric K) : Prop :=
  ∀ x y, Paired φ ψ e x y → L.χ i P x = M.χ i P y

end Reduction
end ReturnComparison.Gaussian
