import Gaussian.Similar

/-! The continuous characters used by the inf clause distinguish
their parameters without choosing a logarithm branch. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

  {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K} {a : Multiset ℂ}

theorem distinguish {z w : ℂ}
    (k : ∀ ζ : ℂ, Complex.exp (z * ζ - conj z * conj ζ) =
      Complex.exp (w * ζ - conj w * conj ζ)) : z = w := by
  by_contra n
  let t := Real.pi * Complex.I / 2
  let ζ := t / (z - w)
  have e : (z - w) * ζ = t := mul_div_cancel₀ _ (sub_ne_zero.mpr n)
  have u : (z * ζ - conj z * conj ζ) - (w * ζ - conj w * conj ζ) = Real.pi * Complex.I := by
    calc
      _ = (z-w) * ζ - conj ((z-w) * ζ) := by rw [map_mul,map_sub]; ring
      _ = _ := by rw [e]; simp [t]; rw [map_ofNat]; ring
  have r := congrArg Complex.exp u
  rw [Complex.exp_sub,k,div_self (Complex.exp_ne_zero _),Complex.exp_pi_mul_I] at r
  norm_num at r

end Parameters

end ReturnComparison.Gaussian
