import Gaussian.ExactPrice

/-! Two readings of a scalar. With keepArch false discard exactly
the infinite fibre. With keepArch true use the original logarithm. -/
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

def profile (keepArch : Bool) (x : Qbar) (v : AlgebraicPrime) :=
  if keepArch = true ∨ v.p ≠ 0 then logSize x v else 0

theorem full_profile (x : Qbar) : profile true x = logSize x := by
  ext
  simp [profile]

theorem simple_profile (d : Bool) (n : x ≠ 0) : AlgebraicPrime.Simple (profile d x) := by
  obtain ⟨S,h⟩ := (log_simple n).supp
  refine ⟨(AlgebraicPrime.locConst_p id).map₂ (log_simple n).loc
    (fun p r => if d = true ∨ p ≠ 0 then r else 0),S,fun v l => ?_⟩
  simp [profile,h v l]

theorem profile_inv (d : Bool) (x : Qbar) : profile d x⁻¹ = -profile d x := by
  funext v
  simp [profile,logSize,Real.log_inv]
  split <;> simp

omit [Sheaves Ω] [Places Ω] in
theorem div_profile_inv (A : Zones Ω) (d : Bool) (n : x ≠ 0) :
    A.div (profile d x⁻¹) = -A.div (profile d x) := by
  rw [profile_inv]
  have s : AlgebraicPrime.Simple (0 : AlgebraicPrime → ℝ) :=
    ⟨AlgebraicPrime.locConst_const 0,∅,fun _ _ => rfl⟩
  simpa only [zero_sub,A.div_zero] using A.div_sub s (simple_profile d n)

omit [Sheaves Ω] [Places Ω] in
theorem div_profile_pow (A : Zones Ω) (d : Bool) (n : x ≠ 0) (m : ℕ) :
    A.div (profile d (x^m)) = m • A.div (profile d x) := by
  have e : profile d (x^m) = (m : ℝ) • profile d x := by
    funext v
    simp only [profile,logSize,map_pow,Real.log_pow,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  rw [e,A.div_smul _ (simple_profile d n),Nat.cast_smul_eq_nsmul]

end Independent
end ReturnComparison.Gaussian
