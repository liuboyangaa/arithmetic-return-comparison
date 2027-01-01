import Gaussian.LineHeight

/-! Scalar powers grow on the original D² scale. Denominators for
an algebraic number and its inverse require only finitely many primes. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}

def logSize (x : Qbar) (v : AlgebraicPrime) := Real.log (v.abs x)

theorem bounded_outside (x : Qbar) :
    ∃ S : Finset ℕ, ∀ v : AlgebraicPrime, v.p ∉ S → v.abs x ≤ 1 := by
  obtain ⟨d,r,h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  refine ⟨Finset.Iic d.natAbs,fun v l => ?_⟩
  have t := lt_of_not_ge fun e => l (Finset.mem_Iic.mpr e)
  have p := v.zero_or_prime.resolve_left (by omega)
  have e : ¬ (v.p : ℤ) ∣ d := by
    intro q
    have := Int.natAbs_le_of_dvd_ne_zero q r
    omega
  simpa [zsmul_eq_mul,AlgebraicPrime.abs_intCast_eq_one p e] using
    AlgebraicPrime.abs_le_one p h

theorem log_simple {x : Qbar} (n : x ≠ 0) : AlgebraicPrime.Simple (logSize x) := by
  obtain ⟨S,f⟩ := bounded_outside x
  obtain ⟨T,g⟩ := bounded_outside x⁻¹
  refine ⟨(AlgebraicPrime.locConst_abs x).map Real.log,S ∪ T,fun v l => ?_⟩
  rw [Finset.notMem_union] at l
  have e : v.abs x = 1 := (f v l.1).antisymm
    ((inv_le_one₀ (v.abs.pos n)).mp (by simpa using g v l.2))
  simp [logSize,e]

def scalar (x : Qbar) : Big := fun D => x ^ (D ^ 2) • 1

theorem scalar_size {x : Qbar} (n : x ≠ 0) : (scalar x).SizeLe (logSize x) := by
  let F := IntermediateField.adjoin ℚ {x}
  have t : x ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨S,f⟩ := bounded_outside x
  refine ⟨log_simple n,⟨F,IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x),.of_forall fun D i j => ?_⟩,
    ⟨S,.of_forall fun D v l i j => ?_⟩,fun v ε e => .of_forall fun D i j => ?_⟩
  · by_cases r : i = j
    · simpa [scalar,r] using _root_.pow_mem t (D^2)
    simp [scalar,r]
  · by_cases r : i = j
    · simpa [scalar,r] using pow_le_one₀ (v.abs.nonneg x) (f v l) (n := D^2)
    simp [scalar,r]
  · by_cases r : i = j
    · have l := Real.log_le_iff_le_exp (y := (D : ℝ) ^ 2 * (logSize x v + ε)) (pow_pos (v.abs.pos n) (D^2))
      simpa [scalar,r] using l.mp (by
        rw [Real.log_pow]
        push_cast
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right e.le) (by positivity))
    simp [scalar,r,(Real.exp_pos _).le]

theorem scalar_mul (x y : Qbar) : scalar x * scalar y = scalar (x*y) := by
  funext D
  simp [scalar,smul_smul,mul_pow,mul_comm]

end Scalars

end ReturnComparison.Gaussian
