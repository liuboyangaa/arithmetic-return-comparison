import Gaussian.SignedWeil

/-! The two generators in the final real-place interface recover
the full quaternionic real Weil group. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
open Quaternion
open GaussianFoundations.Lie.S3 (J)

def complexLine : ℂˣ →* WeilReal :=
  (Units.map ofComplex.toMonoidHom).codRestrict WeilReal (fun _ => Or.inl ⟨rfl,rfl⟩)

theorem complex_value (z : ℂˣ) : (complexLine z).val.val = ((z : ℂ) : ℍ) := rfl

theorem complex_cont : Continuous complexLine := by
  apply Continuous.subtype_mk
  exact Units.isEmbedding_val₀.continuous_iff.mpr
    (ofComplex.toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val))

def jReal : WeilReal :=
  ⟨.mk0 J.val (ne_zero_of_mem_unit_sphere J),Or.inr ⟨rfl,rfl⟩⟩

theorem j_value : jReal.val.val = J.val := rfl

theorem j_sq : jReal * jReal = complexLine (-1) := by
  apply Subtype.ext
  apply Units.ext
  change jReal.val.val * jReal.val.val = _
  rw [j_value,complex_value]
  ext <;> simp

theorem j_conj (z w : ℂˣ) (e : (w : ℂ) = conj (z : ℂ)) :
    jReal * complexLine z = complexLine w * jReal := by
  apply Subtype.ext
  apply Units.ext
  change jReal.val.val * (complexLine z).val.val = (complexLine w).val.val * jReal.val.val
  rw [j_value,complex_value,complex_value,e]
  ext <;> simp

theorem on_complex {x : WeilReal} (h : x.val.val.imJ = 0 ∧ x.val.val.imK = 0) :
    ∃ z : ℂˣ, complexLine z = x := by
  let z : ℂ := ⟨x.val.val.re,x.val.val.imI⟩
  have p : ofComplex z = x.val.val := by
    ext <;> simp [z,h]
  have n : z ≠ 0 := fun e => x.val.ne_zero (by rw [← p,e,map_zero])
  exact ⟨.mk0 z n,Subtype.ext (Units.ext p)⟩

theorem real_cases (x : WeilReal) :
    ∃ z, x = complexLine z ∨ x = jReal * complexLine z := by
  rcases x.property with h|h
  · obtain ⟨z,rfl⟩ := on_complex (x := x) h
    exact ⟨z,Or.inl rfl⟩
  have v : (jReal⁻¹ * x).val.val.imJ = 0 ∧ (jReal⁻¹ * x).val.val.imK = 0 := by
    change (jReal.val.val⁻¹ * x.val.val).imJ = 0 ∧ (jReal.val.val⁻¹ * x.val.val).imK = 0
    rw [j_value]
    simp [h,Quaternion.inv_def]
  obtain ⟨z,e⟩ := on_complex (x := jReal⁻¹ * x) v
  exact ⟨z,Or.inr (by rw [e,mul_inv_cancel_left])⟩

end Realization
end ReturnComparison.Gaussian
