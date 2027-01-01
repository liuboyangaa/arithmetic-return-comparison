import Gaussian.WeilFiniteTied

/-! At any field of definition the Artin value on a test is fixed by
the absolute prime and Galois element. The chosen lift of the prime
and the special unitary argument disappear. -/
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

def observed (s : Test (incK k)) : Class k :=
  (GeneralLinearForms.MainStatements₂.Weil2.atPlace s.v (weilReciprocityMap (pointOf s) ⟨s.σ,test_in_W s⟩))⁻¹

theorem tied_value (h : FiniteTied D u) (s : Test (incK k)) :
    W.artin (incK k) (tiedMap h (s.value D).val) = observed s := by
  obtain ⟨ι,b,t⟩ := h.fin s.p (s.choice D)
  have a := chosen_prime D s
  let σ : WW ⊥ (D.prime s.p (s.choice D)) :=
    ⟨s.σ,by rw [a];exact bottom_test s⟩
  have r := t σ s.c (liftBottom D (s.value D).val) rfl
  have m := b (pointOf s) σ ⟨s.σ,test_in_W s⟩ bot_le a.symm rfl
  rw [← r] at m
  exact inv_eq_iff_eq_inv.mp m

end WeilDescent
end ReturnComparison.Gaussian
