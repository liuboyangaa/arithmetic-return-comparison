import Gaussian.AbsoluteDensity

/-! Finite exceptional characteristics for an absolute algebraic integer.
No finite generation assumption on the absolute integer ring. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Arithmetic
open GaussianFoundations GaussianFoundations.Ideles
open GeneralLinearForms.Unique (Cpt)
open GeneralLinearForms.MainStatements₂
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization
open scoped Classical Pointwise
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    {i : K →+* Qb} {p : Nat.Primes} {n : ℕ} {P : Ideal (𝓞 Qb)} {σ : GQ}
    {D : LocalLanglandsTheory.Datum} {A : Cpt} {L : Langlands}

theorem avoid {z : 𝓞 Qb} (hz : z ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ P : Ideal (𝓞 Qb),
      P.IsMaximal → (p.val : 𝓞 Qb) ∈ P → z ∉ P := by
  let I : Ideal (𝓞 Qb) := Ideal.span {z}
  have j : Ideal.under ℤ I ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hz
    (Ideal.subset_span (Set.mem_singleton _)) (Algebra.IsIntegral.isIntegral z)
  obtain ⟨b,m,k⟩ := Submodule.exists_mem_ne_zero_of_ne_bot j
  have t : Tendsto (Subtype.val : Nat.Primes → ℕ) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
  filter_upwards [t.eventually (eventually_gt_atTop b.natAbs)] with p e P a h g
  have : P.IsMaximal := a
  have : CharP (𝓞 Qb ⧸ P) p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr h)
  have u : I ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr g)
  have l : algebraMap ℤ (𝓞 Qb) b ∈ P := u m
  have d : (p.val : ℤ) ∣ b := (CharP.intCast_eq_zero_iff (𝓞 Qb ⧸ P) p.val b).mp
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr l)
  exact (not_le.mpr e) (Nat.le_of_dvd (Int.natAbs_pos.mpr k) (by
    simpa using Int.natAbs_dvd_natAbs.mpr d))

end WeilDescent.Arithmetic
end ReturnComparison.Gaussian
