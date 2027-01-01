import Gaussian.WeilReadsLocal

/-! The sign and valuation are forced by local support alone in
the presence of a linked target. No local reciprocity theorem is used. -/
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

theorem force_norm (h : W.IsWeil) (r : Linked G ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z)
    {w : Pl K} {x : D.Z} {σ : GQ} (b : D.Weil i w p x σ (-(m : ℤ))) (c : SU2)
    {y : (w.adicCompletion K)ˣ}
    (a : (W.artin i (φ (D.loc p x σ c)))⁻¹ = GeneralLinearForms.MainStatements₂.Weil2.atPlace w y) :
    ‖y.val‖ = ((pnorm w : ℝ)^m)⁻¹ := by
  let s := of_weil b c
  obtain ⟨f,pos,_,e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.mp s.above)
  have u := (on_sub l i _).mpr (loc_in_field b c)
  have v : ReadsDegree W s.p (f*s.m) (φ (D.loc p x σ c)) := reads_at_loc l b e c
  obtain ⟨n,t⟩ := exists_norm_eq_zpow y.ne_zero
  by_cases k : n ≤ 0
  · let j := (-n).toNat
    have d : ‖y.val‖ = ((pnorm w : ℝ)^j)⁻¹ := by
      rw [t,show n = -(j : ℤ) by dsimp [j];omega,zpow_neg,zpow_natCast]
    obtain ⟨v₁,b₁,c₁,o⟩ := reads_place h r s e d
    have z := degree_rigid h u b₁ (inv_injective (a.trans c₁.symm)) v o
    change ‖y.val‖ = ((pnorm s.v : ℝ)^s.m)⁻¹
    rw [Nat.eq_of_mul_eq_mul_left pos z]
    exact d
  · let j := n.toNat
    have d : ‖y.val‖ = (pnorm w : ℝ)^j := by
      rw [t,show n = (j : ℤ) by dsimp [j];omega,zpow_natCast]
    have d' : ‖(y⁻¹).val‖ = ((pnorm w : ℝ)^j)⁻¹ := by simp [d]
    obtain ⟨v₁,b₁,c₁,o⟩ := reads_place h r s e d'
    have z : W.artin i (φ (D.loc p x σ c)) = (W.artin i v₁)⁻¹ := by
      rw [c₁,inv_eq_iff_eq_inv.mp a]
      exact (map_inv (IdeleClassGroup.ofAdicCompletion (𝓞 K) K s.v) y).symm
    have g := (degree_opposite h u b₁ z v o).2
    exact False.elim ((Nat.mul_pos pos (show 0 < j by dsimp [j];omega)).ne' g)

end WeilDescent
end ReturnComparison.Gaussian
