import Gaussian.ScalarProfile
import Gaussian.ClopenTest

/-! Every simple function with zero infinite part is a finite
linear combination of the actual clopen tests. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Places
open GaussianFoundations.Motives (ae_hasOrder)
open GaussianFoundations.Large (Same)
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology MeasureTheory
namespace Independent
open Scalars
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {A C : Zones Ω}
    {V W : Ω.Div} {x : Qbar} {p : Nat.Primes}

variable {φ : AlgebraicPrime → ℝ}

def cell (φ : AlgebraicPrime → ℝ) (s : ℕ × ℝ) :=
  s.2 • oneOn s.1 {u | φ u = s.2}

theorem cell_simple (k : AlgebraicPrime.Simple φ) (s : ℕ × ℝ) :
    AlgebraicPrime.Simple (cell φ s) := by
  have f := simple_oneOn s.1 (s := {u | φ u = s.2}) (k.loc.map (· = s.2))
  refine ⟨f.loc.map (s.2 * ·),{s.1},fun u h => ?_⟩
  simp [cell,oneOn,show u.p ≠ s.1 by simpa using h]

theorem span_tests (k : AlgebraicPrime.Simple φ) (z : ∀ v : AlgebraicPrime, v.p = 0 → φ v = 0) :
    ∃ S : Finset (ℕ × ℝ), (∀ s ∈ S, s.1.Prime) ∧ φ = ∑ s ∈ S, cell φ s := by
  classical
  obtain ⟨F,h⟩ := k.supp
  let S := (F ×ˢ (k.loc.finite_image F).toFinset).filter (fun s => s.1.Prime)
  have mem (v : AlgebraicPrime) (n : φ v ≠ 0) : (v.p,φ v) ∈ S := by
    have e : v.p ∈ F := of_not_not (fun r => n (h v r))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨e,(Set.Finite.mem_toFinset _).mpr ⟨v,e,rfl⟩⟩,
      v.zero_or_prime.resolve_left (fun b => n (z v b))⟩
  refine ⟨S,fun s l => (Finset.mem_filter.mp l).2,?_⟩
  funext v
  rw [Finset.sum_apply,Finset.sum_eq_single (v.p,φ v)]
  · simp [cell,oneOn]
  · intro s _ d
    have j : v ∉ {u : AlgebraicPrime | u.p = s.1} ∩ {u | φ u = s.2} :=
      fun e => d (Prod.ext e.1.symm e.2.symm)
    simp only [cell,Pi.smul_apply,oneOn,indicator_of_notMem j,smul_zero]
  · intro b
    have n : φ v = 0 := of_not_not fun m => b (mem v m)
    simp [cell,n]

end Independent
end ReturnComparison.Gaussian
