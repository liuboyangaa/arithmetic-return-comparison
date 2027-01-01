import Gaussian.WeilRankOne

/-! Each field admits an equivalence between rank-one test agreement
and Artin agreement along any given rational comparison. -/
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

theorem rank_iff_agrees (h : W.IsWeil)
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (C : RationalComparison D D' e) (r : Correspondence D i) (r' : Correspondence D' i) :
    RankOne D D' φ φ' i ↔ Agrees φ.toMonoidHom (φ'.toMonoidHom.comp e.toMonoidHom) i := by
  constructor
  · intro u z m
    let x : fieldGroup D i := ⟨z,(on_sub l i z).mp m⟩
    apply class_ext
    intro χ
    have b : recording D i (rankChar h l i χ) = recording D' i (rankChar h l' i χ) :=
      values_eq.mpr (u χ)
    exact (all_fields C.lies C.opens C.base C.reads r r' b x).symm
  · intro a χ
    obtain ⟨_,ρ,b,t⟩ := matrix_form (rankChar h l' i χ)
    have j : rankChar h l i χ = of_matrices (RationalComparison.rep C.lies b) := by
      refine Subtype.ext (funext (fun x => ?_))
      let y : fieldGroup D' i := ⟨e x.val,(lies_iff C.lies i _).mpr x.property⟩
      change (rankChar h l i χ).val x = (of_matrices b).val y
      rw [t,rankChar_val,rankChar_val]
      exact congrArg (fun v => (χ v : ℂ)) (a x.val ((on_sub l _ _).mpr x.property)).symm
    have w : recording D i (rankChar h l i χ) = recording D' i (rankChar h l' i χ) := by
      rw [j,← t,C.on_fields r r' b]
    exact values_eq.mp w

end WeilDescent
end ReturnComparison.Gaussian
