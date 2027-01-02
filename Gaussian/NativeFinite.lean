import Gaussian.RealizedSupport

/-! Direct route from the NumberFields Langlands record. We only
project the bijection and finite-place parts of its laws. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}

structure FiniteLaws (L : Langlands) (K : Type) [Field K] [NumberField K] : Prop where
  bijection (j : K →+* Qb) : L.Bijection j
  finite (j : K →+* Qb) (p : ℕ) [Fact p.Prime] (v P) : L.IsPlace j p v → L.AtPrime j p v P

theorem of_laws (h : L.Laws K) : FiniteLaws L K := ⟨h.bijection,h.finite⟩

theorem of_model (h : LanglandsGroupUniqueness.IsModel K L) : FiniteLaws L K :=
  ⟨h.bijection,h.finite⟩

omit [NumberField K] in
theorem mem_native : x ∈ L.sub i ↔ (original L).datum.H i x := by
  simp only [Langlands.sub,Subgroup.mem_comap,Subgroup.mem_iInf,MulAction.mem_stabilizer_iff]
  rfl

omit [NumberField K] in
theorem same_group (L : Langlands) (i : K →+* Qb) :
    L.sub i = fieldGroup (original L).datum i := Subgroup.ext fun _ => mem_native

omit [NumberField K] in
theorem conjugate_native {z : L.Z} (h : z ∈ L.sub i) :
    x * z * x⁻¹ ∈ L.sub (shift (original L) x i) := by
  apply mem_native.mpr
  change ∀ a, L.gal (x * z * x⁻¹) (L.gal x (i a)) = L.gal x (i a)
  intro a
  have j : L.gal z (i a) = i a := mem_native.mp h a
  rw [map_mul,map_mul,map_inv,AlgEquiv.mul_apply,AlgEquiv.mul_apply,show (L.gal x)⁻¹ (L.gal x (i a)) = i a from (L.gal x).symm_apply_apply _,j]

theorem native_inverse_degree {g : WeilGroup p × S3}
    (r : v.asIdeal.absNorm = p.val ^ d) (b : WeilGroup.deg g.1 = -((d*m : ℕ) : ℤ)) :
    HasDegree v (p := p.val) g⁻¹ m := by
  change (p.val : ℝ) ^ (-WeilGroup.deg g.1) = (v.asIdeal.absNorm : ℝ) ^ m
  rw [b,neg_neg,zpow_natCast,r,Nat.cast_pow,pow_mul]

end WeilDescent.Native
end ReturnComparison.Gaussian
