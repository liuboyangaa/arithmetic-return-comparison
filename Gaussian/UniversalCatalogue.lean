import Gaussian.UniversalLabels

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


variable [(defect φ).Normal] [(defect ψ).Normal]
  {e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ}

theorem detects_both (c : Reads φ ψ e i P) : Descends φ i P ∧ Descends ψ i P := by
  have a := c 1 1 (by unfold Paired; rw [map_one,map_one,map_one])
  constructor
  · intro x t
    have j : projectDefect φ x = 1 := (projects_kernel φ).ge t
    exact (c x 1 (by unfold Paired; rw [j,map_one,map_one])).trans a.symm
  · intro y t
    have j : projectDefect ψ y = 1 := (projects_kernel ψ).ge t
    exact (c 1 y (by unfold Paired; rw [j,map_one,map_one])).symm.trans a

def Catalogue (φ : L.Z →ₜ* W.W) (ψ : M.Z →ₜ* W.W)
    [(defect φ).Normal] [(defect ψ).Normal]
    (e : L.Z ⧸ defect φ ≃ₜ* M.Z ⧸ defect ψ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], Unramified E → FiniteLaws L E → FiniteLaws M E →
    ∀ (j : E →+* Qb) (Q : Isobaric E),
      (Descends φ j Q ↔ Descends ψ j Q) ∧ (Reads φ ψ e j Q ↔ Descends φ j Q)

variable [(flat s).Normal] [(flat t).Normal]

theorem labels (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    {w : (reduced s u h m).datum.Z ≃ₜ* (reduced t v h n).datum.Z}
    (c : TestComparison (reduced s u h m).datum (reduced t v h n).datum w)
    (p : ∀ x y, Paired φ ψ e x y →
      w ((reduced s u h m).π x) = (reduced t v h n).π y) : Catalogue φ ψ e := by
  intro E _ _ b l d j Q
  have z : Descends φ j Q ∨ Descends ψ j Q → Reads φ ψ e j Q := by
    rw [descends_iff s u h m,descends_iff t v h n]
    have k := agreement_iff s t (reduced s u h m) (reduced t v h n)
      (project_open _ _) (project_open _ _) a r q c b l d (i := j) (P := Q)
    exact fun y x t w => k.mpr y x t (p x t w)
  exact ⟨⟨fun k => (detects_both (z (.inl k))).2,
    fun k => (detects_both (z (.inr k))).1⟩,
    fun k => (detects_both k).1,fun k => z (.inl k)⟩

end Reduction
end ReturnComparison.Gaussian
