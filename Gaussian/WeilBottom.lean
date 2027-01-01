import Gaussian.WeilTest

/-! A test over any finite field of definition gives the very same
Galois element in the local Weil group over the bottom field. -/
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

theorem fixes_bottom (g : GQ) (a : (⊥ : Fld)) : g (incK ⊥ a) = incK ⊥ a := by
  obtain ⟨r,h⟩ := IntermediateField.mem_bot.mp a.property
  change g (a : Qb) = (a : Qb)
  rw [← h]
  exact g.commutes r

theorem bottom_test (s : Test (incK k)) : s.σ ∈ WW ⊥ s.P := by
  obtain ⟨t,_,a,b,_⟩ := s.retarget (incK ⊥) (fixes_bottom s.σ)
  rw [← a,← b]
  exact test_in_W t

theorem chosen_prime (D : Datum) (s : Test (incK k)) :
    D.prime s.p (s.choice D) = s.P :=
  (prime_hit D s.p s.P s.mx s.lies).choose_spec

end WeilDescent
end ReturnComparison.Gaussian
