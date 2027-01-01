import Gaussian.QuotientClock

/-! After comparison, mere finite compatibility suffices to
recover the full closed-kernel criterion and properness. -/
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

open GaussianFoundations.Zeros (URep)
open scoped Classical

theorem in_all_fields (h : W.IsWeil) (l : ∀ z, W.gal (φ z) = D.gal z) (z : D.Z)
    (u : ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
      z ∈ (⁅fieldGroup D j,fieldGroup D j⁆ : Subgroup D.Z).topologicalClosure) : φ z = 1 := by
  apply h.limit
  intro E _ _ j
  apply ((h.abelian _ j).ker _).mpr
  exact push_closed φ (fun y m => (at_artin l j y).mpr m) (u _ j)

theorem pull_below {e : D.Z ≃ₜ* D'.Z}
    (k : ∀ z, D'.gal (e z) = D.gal z) (l : ∀ z, φ' (e z) = φ z)
    (r : KilledBelow D' φ') : KilledBelow D φ := by
  intro z a E _ _ j
  have x : ∀ y, D.gal (e.symm y) = D'.gal y := by
    intro y
    rw [← k,e.apply_symm_apply]
  have w := push_closed (e.symm : D'.Z →ₜ* D.Z)
    (fun y h => (lies_iff x j y).mpr h) (r (e z) ((l z).trans a) E j)
  exact e.symm_apply_apply z ▸ (show e.symm (e z) ∈
    (⁅fieldGroup D j,fieldGroup D j⁆ : Subgroup D.Z).topologicalClosure from w)

structure QuotientFacts (S : Parameters.Clock D A) (φ : D.Z →ₜ* W.W) : Prop where
  onto : Surjective φ
  proper : IsProperMap φ
  closed (z) : φ z = 1 ↔ ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
      z ∈ (⁅fieldGroup D j,fieldGroup D j⁆ : Subgroup D.Z).topologicalClosure
  derived (z) : φ z = 1 ↔ (S.f z).1 = 1 ∧ (S.f z).2 ∈ Der A
  time (z) : (S.f z).1.toAdd = Ideles.pos (W.artin baseQ (φ z))

end WeilDescent
end ReturnComparison.Gaussian
