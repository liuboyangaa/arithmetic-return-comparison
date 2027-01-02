import Gaussian.TiedLifts

/-! A local support condition with no comparison data, no valuation
assumption and no common uniformizer. It allows a finite exceptional
set which may depend on the field. -/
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

variable {u : overField D ⊥ →* overWeil W ⊥}


variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}
open Realization
open RamanujanSelberg (Pl)
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {G : Frames Y} {ψ : Y →ₜ* W.W}

def LiftSupport (D : Datum) (φ : D.Z →ₜ* W.W) (i : K →+* Qb) : Prop :=
  ∀ᶠ v : Pl K in cofinite, ∀ s : Test i, s.v = v →
    ∀ (x : D.Z) (e : D.prime s.p x = s.P), ∃ y : (s.v.adicCompletion K)ˣ,
    (W.artin i (φ (s.lift x e).val))⁻¹ = GeneralLinearForms.MainStatements₂.Weil2.atPlace s.v y

theorem tied_lifts (t : FiniteTied D u) (k : Fld) [NumberField k] :
    LiftSupport D (tiedMap t) (incK k) := by
  refine Filter.Eventually.of_forall fun _ s _ x e =>
    ⟨weilReciprocityMap (pointOf s) ⟨s.σ,test_in_W s⟩,?_⟩
  rw [tied_lift,observed,inv_inv]

theorem linked_lifts (h : W.IsWeil) (r : Linked G ψ) (i : K →+* Qb) :
    LiftSupport G.datum ψ i := by
  refine Filter.Eventually.of_forall fun _ s _ x e => ?_
  have a := s.at_lift e
  obtain ⟨y,t,_⟩ := (hit_iff h r (shift_place a)).mp (hit_of_weil h r a (residue_norm a) s.c)
  exact ⟨y,t⟩

theorem uniform_rank (h : W.IsWeil) (r : Linked G ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z) (l' : ∀ z, W.gal (φ' z) = D'.gal z)
    (a : LiftSupport D φ i) (b : LiftSupport D' φ' i) (χ : Class K →ₜ* Circle) :
    UniformLifts (rankChar h l i χ) (rankChar h l' i χ) := by
  filter_upwards [Maass.Legs.eventually_primesAbove.mpr (a.and (b.and (unramified_read χ)))]
    with p w s q x x' e e'
  have j := w _ (show s.v ∈ Maass.Legs.primesAbove K p by rw [← q]; exact s.above)
  obtain ⟨y,d⟩ := j.1 s rfl x e
  obtain ⟨z,d'⟩ := j.2.1 s rfl x' e'
  have m := (force_norm h r l (s.at_lift e) s.c d).trans
    (force_norm h r l' (s.at_lift e') s.c d').symm
  rw [rankChar_val,rankChar_val,inv_eq_iff_eq_inv.mp d,inv_eq_iff_eq_inv.mp d',map_inv,map_inv,
    j.2.2 y z m]

end WeilDescent
end ReturnComparison.Gaussian
