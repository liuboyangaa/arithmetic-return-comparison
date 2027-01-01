import Gaussian.KernelCriterion

/-! Use the two conjuncts of the published compact comparison
against one reference object. No single-field uniqueness assertion
is assumed for any group in this argument. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (Same Isogenous)

theorem components_of_same {I : Type} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {F : I → A → Prop} {H : I → B → Prop} {γ : A →ₜ* Γ} {δ : B →ₜ* Γ}
    (s : Same F H γ δ) :
    GeneralLinearForms.Unique.Over γ ∧ GeneralLinearForms.Unique.Over δ := by
  obtain ⟨_,_,_,p,_⟩ := s.aligned
  exact ⟨p.1,p.2.1⟩

def Reference (T : Parameters.Clock D' B) : Prop :=
  ∃ (R : Cpt) (F : Nat.Primes → R → Prop) (π : R →ₜ* GQ), Hilbert R ∧
    Same F T.frobenius π T.γ ∧ Isogenous F T.frobenius π T.γ

theorem reference_supplies (r : Reference T) (s : CentralKernel.Separated (Der B)) :
    GeneralLinearForms.Unique.Over T.γ ∧ Hilbert B := by
  obtain ⟨R,F,π,h,j,k⟩ := r
  exact ⟨(components_of_same j).2,hilbert_of_isogeny h (CentralKernel.original_isogeny.mp k) s⟩

open GeneralLinearForms.MainStatements₂ (Langlands)
theorem original_kernel (L : Langlands) {u : L.Z →ₜ* W.W}
    (P : Parameters.Clock (original L).datum B) (h : W.IsWeil) (p : W.IsQuotient L u)
    (r : Reference P) (s : CentralKernel.Separated (Der B))
    {z : L.Z} : u z = 1 ↔ (P.f z).1 = 1 ∧ (P.f z).2 ∈ Der B :=
  kernel_iff P (reference_supplies P r s).1 h (original_link L p).gal (original_below L p)

end WeilDescent

end ReturnComparison.Gaussian
