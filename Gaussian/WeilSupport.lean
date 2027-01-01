import Gaussian.WeilCollapse

/-! One first-degree test with an idèle supported at the given
finite place, outside a finite set, suffices on the source. -/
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

variable {p : Nat.Primes} {n m d a b f : ℕ} {u v : W.W} {ζ : Qb}

open Realization
open RamanujanSelberg (Pl)
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {G : Frames Y} {ψ : Y →ₜ* W.W}

def Supported (D : Datum) (φ : D.Z →ₜ* W.W) (i : K →+* Qb) : Prop :=
  ∀ᶠ w in cofinite, ∀ s : Test i, s.v = w →
    ∃ p x σ c, D.Weil i w p x σ (-(1 : ℤ)) ∧
      ∃ y : (w.adicCompletion K)ˣ, (W.artin i (φ (D.loc p x σ c)))⁻¹ =
        GeneralLinearForms.MainStatements₂.Weil2.atPlace w y

theorem first_over (s : Test (incK k)) :
    ∃ t : Test (incK k), t.v = s.v ∧ t.m = 1 := by
  have := s.mx
  obtain ⟨g,u,b⟩ := exists_frob k s.P
  refine ⟨⟨s.v,s.p,s.P,s.mx,s.lies,s.below,g⁻¹,?_,1,⟨0,1,by simp,?_⟩,1⟩,rfl,rfl⟩
  · intro x
    exact (IntermediateField.mem_fixingSubgroup_iff k _).mp (inv_mem u) _ x.property
  · intro x
    have t := s.P.neg_mem (b (g⁻¹ • x))
    rw [under_test s,show Nat.card (𝓞 k ⧸ s.v.asIdeal) = s.v.asIdeal.absNorm from rfl] at t
    simpa using t

theorem tied_support {u : overField D ⊥ →* overWeil W ⊥}
    (t : FiniteTied D u) (k : Fld) [NumberField k] :
    Supported D (tiedMap t) (incK k) := by
  refine Filter.Eventually.of_forall fun w s j => ?_
  subst w
  obtain ⟨a,z,m⟩ := first_over s
  rw [← z]
  have b := a.weil D
  rw [m] at b
  refine ⟨_,_,_,a.c,b,weilReciprocityMap (pointOf a) ⟨a.σ,test_in_W a⟩,?_⟩
  change (W.artin (incK k) (tiedMap t (a.value D).val))⁻¹ = _
  rw [tied_value,observed,inv_inv]

end WeilDescent
end ReturnComparison.Gaussian
