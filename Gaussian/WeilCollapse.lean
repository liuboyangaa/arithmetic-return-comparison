import Gaussian.WeilForceNorm

/-! Any one first-degree lift determines the rank-one test at every
power at that place, outside a finite set depending on the character. -/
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

theorem first_powers {w : Pl K} {x : D.Z} {σ : GQ} (t : D.Weil i w p x σ (-(1 : ℤ))) (m : ℕ) :
    D.Weil i w p x (σ^m) (-(m : ℤ)) := by
  refine ⟨t.1,?_,?_⟩
  · intro a
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,AlgEquiv.mul_apply,t.2.1,ih]
  · simpa using deg_pow t.2.2 m

theorem collapse_at (h : W.IsWeil) (l : ∀ z, W.gal (φ z) = D.gal z)
    (r : Correspondence D i) (χ : Class K →ₜ* Circle) :
    ∀ᶠ w in cofinite, ∀ (s : Test i), s.v = w → ∀ p x σ c, D.Weil i w p x σ (-(1 : ℤ)) →
      (χ (W.artin i (φ (s.value D).val)) : ℂ) =
        ((χ (W.artin i (φ (D.loc p x σ c))) : ℂ))^s.m := by
  obtain ⟨_,ρ,b,t⟩ := matrix_form (rankChar h l i χ)
  obtain ⟨a,_,u⟩ := r.forms _ _ b
  filter_upwards [u] with w f s k p x σ c j
  subst w
  let z : fieldGroup D i := ⟨_,loc_in_field j c⟩
  let π := χ.comp ((recip h i).comp (subMap l i))
  change (rankChar h l i χ).val (s.value D) = (π z : ℂ)^s.m
  rw [← Circle.coe_pow,← map_pow]
  change _ = (rankChar h l i χ).val (z^s.m)
  rw [← t]
  change (ρ (s.value D).val).trace = (ρ (D.loc p x σ c ^ s.m)).trace
  rw [← loc_pow j]
  exact (f _ _ _ _ _ (s.weil D)).trans (f _ _ _ _ _ (first_powers j s.m)).symm

end WeilDescent
end ReturnComparison.Gaussian
