import Gaussian.ComplexRefinement

/-! Restrictions of the projected Galois action on the chosen
finite normal refinement recover the quotient and the Weil action. -/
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

theorem refine_action (h : GeneralLinearForms.Unique.Over S.γ)
    (t : ∀ z, W.gal (φ z) = D.gal z)
    (H : Subgroup A) (o : IsOpen (H : Set A)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
      (_ : IsTotallyComplex E) (i : E →+* Qb) (V : Subgroup A) (_ : V.Normal)
      (d : A →* Gal(E/ℚ)), V ≤ H ∧ IsOpen (V : Set A) ∧ Surjective d ∧
        (∀ x, d x = 1 ↔ x ∈ V) ∧ (∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) ∧
        ∀ g, W.act (φ (sec S g)) i = i.comp (d g).toRingEquiv.toRingHom := by
  obtain ⟨O,B⟩ := open_image h H o
  obtain ⟨U,⟨N,L⟩,m,j⟩ := complex_refinement _ O
  obtain ⟨F,e⟩ := open_fixed_field U L
  let E := fixedField U
  let i := algebraMap E Qb
  let d : A →* Gal(E/ℚ) := (AlgEquiv.restrictNormalHom E).comp S.γ.toMonoidHom
  have p : d.ker = pre S.γ U := by
    change ((AlgEquiv.restrictNormalHom E : GalQ →* Gal(E/ℚ)).ker).comap S.γ.toMonoidHom = _
    rw [restrictNormalHom_ker,show E.fixingSubgroup = U from e]
  refine ⟨E,_,F,inferInstance,j,i,pre S.γ U,?_,d,
    fun x k => (B _).mp (m k),L.preimage S.γ.continuous,
    (AlgEquiv.restrictNormalHom_surjective Qb).comp S.onto,
    fun x => ?_,fun z => ?_,fun g => ?_⟩
  · rw [← p];infer_instance
  · rw [← p];rfl
  · change φ z ∈ W.sub i ↔ S.γ (S.f z).2 ∈ U
    rw [← show E.fixingSubgroup = U from e,sub_iff,t,S.gal,IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun b x k => b ⟨x,k⟩,fun b x => b _ x.2⟩
  · apply RingHom.ext
    intro x
    change W.gal (φ (sec S g)) (i x) = i (d g x)
    rw [t,← S.gal,sec_val]
    exact (AlgEquiv.restrictNormal_commutes (S.γ g) E x).symm

end WeilDescent
end ReturnComparison.Gaussian
