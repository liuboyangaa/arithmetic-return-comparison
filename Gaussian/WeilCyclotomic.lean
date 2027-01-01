import Gaussian.WeilAllFields
import Gaussian.Cyclotomic

/-! A cyclotomic measurement factors through every Artin class. This
detects signs and degree without assuming the local valuation formula. -/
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

open scoped commutatorElement

theorem artin_cyclotomic [NeZero n] (r : IsPrimitiveRoot ζ n)
    (h : W.IsWeil) (s : u ∈ W.sub i) (t : v ∈ W.sub i) (k : W.artin i u = W.artin i v) :
    W.gal u⁻¹ ζ = W.gal v⁻¹ ζ := by
  let c : W.W →* (ZMod n)ˣ := (r.autToPow ℚ).comp W.gal.toMonoidHom
  have op : IsOpen (c.ker : Set W.W) := (character_open r 1).preimage W.gal.continuous
  have m : (⁅W.sub i,W.sub i⁆ : Subgroup W.W).topologicalClosure ≤ c.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_of_isOpen _ op)
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    exact by rw [mul_right_comm (c x),mul_inv_cancel,one_mul,mul_inv_cancel]
  have b : W.Kills i (u * v⁻¹) := by
    refine ⟨mul_mem s (inv_mem t),?_⟩
    rw [(h.abelian _ _).mul _ s _ (inv_mem t),artin_inv h t,k,mul_inv_cancel]
  have e := MonoidHom.mem_ker.mp (m (((h.abelian _ _).ker _).mp b))
  rw [map_mul,map_inv,mul_inv_eq_one] at e
  have g : r.autToPow ℚ (W.gal u⁻¹) = r.autToPow ℚ (W.gal v⁻¹) := by
    change c u⁻¹ = c v⁻¹
    rw [map_inv,map_inv,e]
  rw [← r.autToPow_spec ℚ,← r.autToPow_spec ℚ (W.gal v⁻¹),g]

end WeilDescent
end ReturnComparison.Gaussian
