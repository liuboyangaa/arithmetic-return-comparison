import Gaussian.WeilCriterion

/-! Only preservation of the rational attachment relation in one
direction is needed to impose the rank-one conditions at ALL fields. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}

def RationalLabels (D D' : Datum) (e : D.Z ≃ₜ* D'.Z) : Prop :=
  ∀ (n : ℕ) (ρ : D'.Z → LocalLanglandsTheory.Mat n) (Y : RamanujanSelberg.RealIsobaricSum ℚ),
    D'.Attached baseQ ρ Y → D.Attached baseQ (ρ ∘ e) Y

theorem read_of_labels (u : D.Laws baseQ) (u' : D'.Laws baseQ)
    (j : RationalLabels D D' e) : RationalRead (D := D) (D' := D') e := by
  rintro _ ⟨n,ρ,rfl⟩
  let π := ρ.comp (⟨e.symm.toMonoidHom,e.symm.continuous⟩ : D'.Z →ₜ* D.Z)
  let μ : D'.Z → LocalLanglandsTheory.Mat n := fun y => (π y).val
  have b : D'.IsRep baseQ μ := by
    refine ⟨?_,fun g h _ _ => ?_,fun g _ => (π g).property.1,π.continuous.subtype_val.continuousOn⟩
    · simp [μ]
    · simp [μ]
  obtain ⟨Y,c⟩ := u'.aut n μ b
  have d := j n μ Y c
  have r : recording D baseQ (of_matrices d.2.1) = recording D' baseQ (of_matrices b) := by
    apply values_eq.mpr
    filter_upwards [c.2.2] with v a s t
    subst v
    obtain ⟨z,m,k⟩ := a
    exact (u.good n _ _ d s.v z m _ _ _ _ _ (s.weil D)).trans
      (k _ _ _ _ _ (s.weil D')).symm
  filter_upwards [recordings_eq.mp r] with p a s t
  have b := a s t
  change (ρ (e.symm (e (s.value D).val))).val.trace =
    (ρ (e.symm (s.value D').val)).val.trace at b
  rw [e.symm_apply_apply] at b
  exact b

theorem necessary (h : W.IsWeil)
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (o : IsOpenMap D.gal) (u : D.Laws baseQ) (u' : D'.Laws baseQ)
    (r : Correspondence D i) (r' : Correspondence D' i)
    (q : ∀ z, φ' (e z) = φ z) (j : RationalLabels D D' e) :
    RankOne D D' φ φ' i := by
  have C : RationalComparison D D' e :=
    ⟨fun z => by rw [← l',q,l],o,of_laws u,read_of_labels u u' j⟩
  apply (rank_iff_agrees h l l' C r r').mpr
  exact fun z _ => congrArg (W.artin i) (q z)

end WeilDescent
end ReturnComparison.Gaussian
