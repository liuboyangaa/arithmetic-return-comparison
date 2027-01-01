import Gaussian.FieldKernel

/-! The kernel criterion directly on a fixed projection. No
surjectivity or prior normalization of the time coordinate is used. -/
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

open scoped commutatorElement

theorem no_time (l : KilledBelow D' φ') {z : D'.Z} (u : φ' z = 1) :
    (T.f z).1 = 1 := by
  let f : D'.Z →ₜ* Time := (ContinuousMonoidHom.fst _ _).comp (T.f : D'.Z →ₜ* Time × B)
  have a : (⁅fieldGroup D' baseQ,fieldGroup D' baseQ⁆ : Subgroup D'.Z).topologicalClosure ≤
      f.toMonoidHom.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ (GeneralLinearForms.Unique.isClosed_continuousHomKer f)
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  exact a (l _ u _ baseQ)

theorem kernel_iff (g : GeneralLinearForms.Unique.Over T.γ)
    (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z) (l : KilledBelow D' φ')
    {z : D'.Z} : φ' z = 1 ↔ (T.f z).1 = 1 ∧ (T.f z).2 ∈ Der B := by
  refine ⟨fun u => ⟨no_time T l u,kernel_derived T g t l u⟩,fun m => ?_⟩
  have e : sec T (T.f z).2 = z := T.f.injective ((sec_val T _).trans (Prod.ext m.1.symm rfl))
  exact e ▸ derived_kernel T g h t m.2

open GeneralLinearForms.MainStatements₂ (Langlands)
theorem original_below (L : Langlands) {u : L.Z →ₜ* W.W} (p : W.IsQuotient L u) :
    KilledBelow (original L).datum u := by
  intro z h E _ _ j
  have t : L.sub j = fieldGroup (original L).datum j := by
    ext x
    rw [Langlands.sub,Subgroup.mem_comap,Subgroup.mem_iInf]
    exact Iff.rfl
  rw [← t]
  exact (p.ker z).mp h E j

end WeilDescent

end ReturnComparison.Gaussian
