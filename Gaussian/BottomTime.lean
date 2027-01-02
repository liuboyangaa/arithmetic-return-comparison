import Gaussian.BottomModulus

/-! Local degrees of either sign, including inertia and the
entire special unitary factor. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open GaussianFoundations
open GeneralLinearForms.Unique (Cpt)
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

variable {p : Nat.Primes} {σ : GQ} {n : ℤ}

theorem loc_inv_law (a : Deg (D.P p) p σ n) (c : SU2) :
    D.w p σ⁻¹ * D.s p c⁻¹ = (D.w p σ * D.s p c)⁻¹ := by
  have j := D.w_mul p _ _ _ _ (degree_zero _ _) (degree_zero _ _)
  rw [mul_one] at j
  have e := D.w_mul p _ _ _ _ a (inv_deg _ _ a)
  rw [mul_inv_cancel,mul_eq_left.mp j.symm] at e
  have d : D.w p σ⁻¹ = (D.w p σ)⁻¹ := eq_inv_of_mul_eq_one_right e.symm
  rw [D.comm _ _ _ _ (inv_deg _ _ a),d,map_inv,mul_inv_rev]

theorem bottom_time (h : W.IsWeil) (r : Linked G ψ) (t : FiniteTied D u)
    (a : Deg (D.P p) p σ n) (c : SU2) :
    pos (bottomWeight h (tiedMap t (D.w p σ * D.s p c))) = (n : ℝ) * Real.log p := by
  rcases le_total n 0 with k | k
  · obtain ⟨m,b⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr k)
    have z := neg_eq_iff_eq_neg.mp b
    subst n
    rw [Int.cast_neg,Int.cast_natCast]
    exact bottom_negative h r t a c
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le k
  have q := bottom_negative h r t (m := m) (inv_deg _ _ a) c⁻¹
  rw [loc_inv_law a,map_inv,map_inv,Ideles.pos_inv,neg_mul,neg_inj] at q
  simpa using q

end WeilDescent
end ReturnComparison.Gaussian
