import Gaussian.WeilHilbert

/-! Pulling back a character of the full group to the field subgroup
and descending along Artin. This includes the continuous time factors. -/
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

open scoped commutatorElement

theorem full_descent (h : W.IsWeil) (t : ∀ z, W.gal (φ z) = D.gal z)
    (q : Surjective φ) (p : IsProperMap φ) (k : KilledBelow D φ)
    (i : K →+* Qb) (η : D.Z →ₜ* Circle) :
    ∃ χ : HCh K, ∀ z, φ z ∈ W.sub i → χ (W.artin i (φ z)) = η z := by
  let U := above (D := D) φ i
  have r (z : U) (m : toClass (D := D) h φ i z = 1) : η z.val = 1 := by
    have w := ((h.abelian _ i).ker (φ z)).mp ⟨z.2,m⟩
    have d := pull_derived φ p.isClosedMap (map_field t q i) (fun x u => k x u _ i) w
    change z.val ∈ η.toMonoidHom.ker
    refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage η.continuous) d
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    change η ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  obtain ⟨χ,c⟩ := descend_circle (toClass (D := D) h φ i) (class_onto h q i)
    (class_proper h p i).isClosedMap (η.comp (GeneralLinearForms.Unique.incl U)) r
  exact ⟨χ,fun z e => c ⟨z,e⟩⟩

def tick : Time →ₜ* D.Z :=
  ⟨S.f.symm.toMonoidHom.comp (MonoidHom.inl _ _),
    S.f.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem tick_val (x : Time) : S.f (tick S x) = (x,1) := S.f.apply_symm_apply _

theorem tick_sec (z : D.Z) : tick S (S.f z).1 * sec S (S.f z).2 = z := by
  apply S.f.injective
  rw [map_mul,tick_val,sec_val]
  simp

end WeilDescent
end ReturnComparison.Gaussian
