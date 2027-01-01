import Gaussian.WeilNormalize

/-! Necessary and sufficient rank-one criterion. The initial comparison
need only see Galois and rational traces. -/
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

theorem projection_iff (h : W.IsWeil) (q : Surjective φ)
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (o : IsOpenMap D.gal) (u : D.Laws baseQ) (u' : D'.Laws baseQ)
    (a : ∃ᶠ n in atTop, Correspondence D (towerAt n) ∧ Correspondence D' (towerAt n)) :
    (∃ f : D.Z ≃ₜ* D'.Z, (∀ z, φ' (f z) = φ z) ∧ RationalLabels D D' f) ↔
    (∃ e : D.Z ≃ₜ* D'.Z, RationalComparison D D' e) ∧
      ∃ᶠ n in atTop, Correspondence D (towerAt n) ∧ Correspondence D' (towerAt n) ∧
        RankOne D D' φ φ' (towerAt n) := by
  constructor
  · rintro ⟨f,b,j⟩
    exact ⟨⟨f,fun z => by rw [← l',b,l],o,of_laws u,read_of_labels u u' j⟩,
      a.mono fun _ t => ⟨t.1,t.2,necessary h l l' o u u' t.1 t.2 b j⟩⟩
  · rintro ⟨⟨e,C⟩,t⟩
    obtain ⟨g,_,c,b⟩ := correct_projection h q l l' C t
    exact ⟨_,b,fun _ _ _ => (c.same_attached (of_laws u) (of_laws u')).mp⟩

theorem tied_rank {u : overField D ⊥ →* overWeil W ⊥} {v : overField D' ⊥ →* overWeil W ⊥}
    (s : FiniteTied D u) (t : FiniteTied D' v) (k : Fld) [NumberField k] :
    RankOne D D' (tiedMap s) (tiedMap t) (incK k) := by
  intro χ
  exact Filter.Eventually.of_forall fun _ x _ => by rw [tied_value,tied_value]

end WeilDescent
end ReturnComparison.Gaussian
