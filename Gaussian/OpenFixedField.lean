import Gaussian.RankOneDescent

/-! The image of an open subgroup need not be normal. A single
normalizer still acts on its fixed field. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal componentMapKernel)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ Qbar)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Topology Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W}

open GeneralLinearForms.Unique (Over Normalises)
open IntermediateField

theorem open_fixed_field (U : Subgroup GalQ) (o : IsOpen (U : Set GalQ)) :
    NumberField (fixedField U) ∧ (fixedField U).fixingSubgroup = U := by
  have e : (fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen o⟩
  have := (InfiniteGalois.isOpen_iff_finite (fixedField U)).mp (by rw [e]; exact o)
  exact ⟨{},e⟩

theorem fixed_automorphism (U : Subgroup GalQ) (o : IsOpen (U : Set GalQ))
    (s : GalQ) (k : Normalises s U) :
    ∃ τ : Gal(fixedField U/ℚ), ∀ x : fixedField U, (τ x : Qbar) = s x := by
  have := (open_fixed_field U o).1
  have l (x : fixedField U) : s (x : Qbar) ∈ fixedField U := by
    apply (mem_fixedField_iff ..).mpr
    intro f m
    have a : s⁻¹ * f * s ∈ U := (k _).mp (by
      rw [show s * (s⁻¹ * f * s) * s⁻¹ = f by group]
      exact m)
    have b := (mem_fixedField_iff ..).mp x.2 _ a
    exact s.symm.injective ((show s.symm (f (s x)) = x from b).trans
      (s.symm_apply_apply x).symm)
  let f : fixedField U →ₐ[ℚ] fixedField U :=
    (s.toAlgHom.comp (fixedField U).val).codRestrict _ l
  exact ⟨.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f),fun _ => rfl⟩

theorem open_image {γ : A →ₜ* GalQ} (r : GeneralLinearForms.Unique.Over γ) (V : Subgroup A) (o : IsOpen (V : Set A)) :
    IsOpen (V.map γ.toMonoidHom : Set GalQ) ∧ ∀ x, γ x ∈ V.map γ.toMonoidHom ↔ x ∈ V := by
  refine ⟨γ.toMonoidHom.isOpenMap_of_sigmaCompact r.1 γ.continuous _ o,fun x => ?_⟩
  obtain ⟨U,b,i⟩ := smaller_base (Γ := { G := GalQ }) r o
  refine ⟨?_,fun m => ⟨x,m,rfl⟩⟩
  rintro ⟨y,m,e⟩
  change γ y = γ x at e
  have t : x * y⁻¹ ∈ pre γ U := by
    change γ (x*y⁻¹) ∈ U
    rw [map_mul,map_inv,e,mul_inv_cancel]
    exact one_mem _
  exact (V.mul_mem_cancel_right (inv_mem m)).mp (i t)

end WeilDescent

end ReturnComparison.Gaussian
