import Gaussian.FiniteSeparation
import Gaussian.ExactPrice

/-! Compress valuation comparisons pointwise. The exceptional
ratios are finite even as both places vary over all primes. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology
namespace Independent
open Scalars
variable {x y : Qbar} {u v : AlgebraicPrime}

theorem differences_finite (n : x ≠ 0) :
    (range fun r : AlgebraicPrime × AlgebraicPrime =>
      logSize x r.1 - logSize x r.2).Finite := by
  have h := log_simple n
  obtain ⟨S,k⟩ := h.supp
  have l : (range (logSize x)).Finite := by
    refine ((h.loc.finite_image S).insert 0).subset ?_
    rintro _ ⟨u,rfl⟩
    by_cases a : u.p ∈ S
    · exact Or.inr ⟨u,a,rfl⟩
    exact Or.inl (k u a)
  refine (l.image2 (· - ·) l).subset ?_
  rintro _ ⟨⟨u,v⟩,rfl⟩
  exact ⟨_,mem_range_self u,_,mem_range_self v,rfl⟩

theorem compress_valuations (n : x ≠ 0) (k : y ≠ 0) :
    ∃ z : Qbar, z ≠ 0 ∧ ∀ u v, logSize z u = logSize z v →
      logSize x u = logSize x v ∧ logSize y u = logSize y v := by
  obtain ⟨b,l⟩ := ((differences_finite n).image2 (· / ·) (differences_finite k)).bddAbove
  obtain ⟨m,a⟩ := exists_nat_gt b
  have j (u : AlgebraicPrime) :
      logSize (x / y^m) u = logSize x u - m * logSize y u := by
    simp [logSize,Real.log_div (u.abs.pos n).ne' (pow_ne_zero m (u.abs.pos k).ne'),Real.log_pow]
  refine ⟨x / y^m,div_ne_zero n (pow_ne_zero m k),fun u v e => ?_⟩
  rw [j,j] at e
  have d : logSize x u - logSize x v = m * (logSize y u - logSize y v) := by linarith
  have p : logSize y u = logSize y v := by
    by_contra ne
    have r : (logSize x u - logSize x v) / (logSize y u - logSize y v) ≤ b :=
      l ⟨_,mem_range_self (u,v),_,mem_range_self (u,v),rfl⟩
    rw [d,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)] at r
    exact a.not_ge r
  exact ⟨by rw [p] at e; linarith,p⟩

end Independent
end ReturnComparison.Gaussian
