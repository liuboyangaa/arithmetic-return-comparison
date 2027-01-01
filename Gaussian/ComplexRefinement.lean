import Gaussian.WeilHilbert

/-! The normal refinements used for the infinity-type argument may
always be chosen totally complex. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal HCh mv Types St_weil)
open GaussianFoundations GaussianFoundations.Ideles
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W} {V : Subgroup A}

open IntermediateField

omit [NumberField K] in
theorem complex_of_root (x : K) (e : x ^ 2 = -1) : IsTotallyComplex K := by
  refine ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp fun r => ?_⟩
  let f : K →+* ℝ := InfinitePlace.embedding_of_isReal r
  have a := congrArg f e
  rw [map_pow,map_neg,map_one] at a
  exact (not_lt.mpr (sq_nonneg (f x))) (a.trans_lt (by norm_num))

theorem complex_refinement (H : Subgroup GalQ) (o : IsOpen (H : Set GalQ)) :
    ∃ U : Subgroup GalQ, IsOpenNormal U ∧ U ≤ H ∧ IsTotallyComplex (fixedField U) := by
  obtain ⟨a,k⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) (show 0 < 2 by decide)
  let L := adjoin ℚ ({a} : Set Qb)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have ao : IsOpen (L.fixingSubgroup : Set GalQ) := L.fixingSubgroup_isOpen
  obtain ⟨U,j,d⟩ := GeneralLinearForms.Unique.GenericP.exists_on (Γ := { G := GalQ })
    ((o.inter ao).mem_nhds (show (1 : GalQ) ∈ (H : Set GalQ) ∩ (L.fixingSubgroup : Set GalQ)
      from ⟨H.one_mem,L.fixingSubgroup.one_mem⟩))
  refine ⟨U,j,fun _ b => (d b).1,?_⟩
  have b : a ∈ fixedField U := by
    apply (mem_fixedField_iff ..).mpr
    intro σ h
    have v : σ ∈ L.fixingSubgroup := (d h).2
    exact (IntermediateField.mem_fixingSubgroup_iff ..).mp v _ (subset_adjoin _ _ (Set.mem_singleton a))
  exact complex_of_root (⟨a,b⟩ : fixedField U) (Subtype.ext k)

end WeilDescent
end ReturnComparison.Gaussian
