import Gaussian.PointedComparison
import Gaussian.ChangeDegree

/-! The residue-field convention in the final Langlands interface
recovers precisely the original p-adic Weil group, at signed degrees. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

theorem positive_deg {m : ℕ} :
    Deg (place ι) p σ m ↔ ∃ w : WeilGroup p, WeilGroup.deg w = m ∧ res ι w = σ := by
  rw [exists_res_iff]
  constructor
  · rintro ⟨a,b,h,k⟩ x
    have : CharP (𝓞 Qb ⧸ place ι) p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr
      (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (prime_mem ι))
    have r : a = m+b := by omega
    have v := Ideal.Quotient.eq_zero_iff_mem.mpr (k x)
    rw [map_sub,sub_eq_zero,map_pow,map_pow,r,pow_add,pow_mul] at v
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero,map_pow]
    apply iterateFrobenius_inj _ p.val b
    rw [iterateFrobenius_def,iterateFrobenius_def]
    exact v
  · intro k
    exact ⟨m,0,by simp,fun x => by simpa using k x⟩

theorem inv_deg (P : Ideal (𝓞 Qb)) (q : ℕ) (d : Deg P q σ n) :
    Deg P q σ⁻¹ (-n) := by
  obtain ⟨a,b,rfl,k⟩ := d
  refine ⟨b,a,by omega,fun x => ?_⟩
  simpa using P.neg_mem (k (σ⁻¹ • x))

theorem signed_degree :
    Deg (place ι) p σ n ↔ ∃ w : WeilGroup p, WeilGroup.deg w = n ∧ res ι w = σ := by
  rcases le_total 0 n with h|h
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact positive_deg
  obtain ⟨m,e⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h)
  constructor
  · intro d
    have k := inv_deg _ _ d
    rw [e,positive_deg] at k
    obtain ⟨w,a,b⟩ := k
    exact ⟨w⁻¹,by simp [a,← e],by simp [b]⟩
  · rintro ⟨w,u,rfl⟩
    have a := (positive_deg (p := p) (ι := ι) (σ := res ι w⁻¹) (m := m)).mpr
      ⟨w⁻¹,by simpa [u] using e,rfl⟩
    simpa [← e] using inv_deg _ _ a

end Realization
end ReturnComparison.Gaussian
