import Gaussian.Similar

/-! Reversibility includes the shifts of charts, not just the abstract group. -/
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

namespace Similar
variable (S : Similar D D')

def symm : Similar D' D where
  q := S.q.symm
  lies x := by rw [← S.lies,S.q.apply_symm_apply]
  r p := S.q.symm (S.r p)⁻¹
  prime p y := by rw [S.prime,map_mul,S.q.apply_symm_apply,S.q.apply_symm_apply,
    mul_inv_cancel_left]
  loc := by
    intro L _ _ η w p y σ c i k
    apply S.q.injective
    rw [S.q.apply_symm_apply]
    have e : S.r p * S.q (S.q.symm (S.r p)⁻¹ * S.q.symm y) = y := by
      rw [map_mul,S.q.apply_symm_apply,S.q.apply_symm_apply,mul_inv_cancel_left]
    have a := S.weil (ε := η) w p (S.q.symm (S.r p)⁻¹ * S.q.symm y) σ i
    rw [e] at a
    rw [S.loc c (a.mpr k),e]
  b := S.q.symm S.b⁻¹
  line u := by
    apply S.q.injective
    rw [map_mul,map_mul,S.q.apply_symm_apply,S.q.apply_symm_apply,
      inv_mul_eq_iff_eq_mul,← mul_assoc,S.line,mul_inv_cancel_right]
  real := by
    apply S.q.injective
    rw [map_mul,map_mul,S.q.apply_symm_apply,S.q.apply_symm_apply,
      inv_mul_eq_iff_eq_mul,← mul_assoc,S.real,mul_inv_cancel_right]

omit [NumberField K] in
theorem oriented_symm (a : S.Oriented ε) : S.symm.Oriented ε := by
  intro y
  rw [a]
  simp [symm]

end Similar
end Parameters

end ReturnComparison.Gaussian
