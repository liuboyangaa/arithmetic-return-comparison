import Gaussian.WeilNecessary

/-! Normalize an arbitrary rational comparison without a compact factor,
isogeny or separation hypothesis. -/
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

theorem correct_rational (C : RationalComparison D D' e)
    {g : D.Z} (m : D.gal g = 1) : RationalComparison D D' (adjust e g) := by
  refine ⟨?_,C.opens,C.base,?_⟩
  · intro z
    rw [adjust_apply,C.lies,map_mul,map_mul,map_inv,m,one_mul,inv_one,mul_one]
  · rintro _ ⟨n,ρ,rfl⟩
    filter_upwards [C.reads _ ⟨n,ρ,rfl⟩] with p a s t
    refine (a s t).trans (Parameters.Clock.tr_eq ?_)
    apply isConj_iff.mpr
    refine ⟨ρ g⁻¹,?_⟩
    rw [← map_inv,← map_mul,← map_mul,inv_inv]
    rfl

theorem correct_projection (h : W.IsWeil) (q : Surjective φ)
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (C : RationalComparison D D' e)
    (a : ∃ᶠ n in atTop, Correspondence D (towerAt n) ∧ Correspondence D' (towerAt n) ∧
      RankOne D D' φ φ' (towerAt n)) :
    ∃ g : D.Z, D.gal g = 1 ∧ RationalComparison D D' (adjust e g) ∧
      ∀ z, φ' (adjust e g z) = φ z := by
  have b : Over φ.toMonoidHom (φ'.toMonoidHom.comp e.toMonoidHom) := by
    intro z
    change W.gal (φ z) = W.gal (φ' (e z))
    rw [l,l',C.lies]
  obtain ⟨u,v,t⟩ := rigidity h b
    (a.mono fun _ j => (rank_iff_agrees h l l' C j.1 j.2.1).mp j.2.2)
  obtain ⟨g,r⟩ := q u⁻¹
  have d : D.gal g = 1 := by rw [← l,r,map_inv,v,inv_one]
  refine ⟨g,d,correct_rational C d,fun z => ?_⟩
  have f : φ' (e (g*z*g⁻¹)) = u * φ (g*z*g⁻¹) * u⁻¹ := t _
  refine f.trans ?_
  rw [map_mul,map_mul,map_inv,r]
  group

end WeilDescent
end ReturnComparison.Gaussian
