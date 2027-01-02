import Gaussian.IntegralDescent
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.IntegralPowers

/-! Pass from integral reductions to local approximations of an arbitrary
element by clearing one denominator to an entire power. -/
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

open GeneralLinearForms.Proofs₂.LocalGlobalPowers GeneralLinearForms.ConverseTheoremPreliminaries

theorem power_of_density (a : DenseLifts) : PowerInExtensionOfPowerModAlmostAll := by
  intro k F _ _ _ _ _ N ζ x hN prim places
  obtain ⟨⟨d,r⟩,t,m⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (𝓞 k)) x
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let D := algebraMap (𝓞 k) k d
  let X := t * d ^ n
  have dx : algebraMap (𝓞 k) k t = D * x := m.trans (Algebra.smul_def d x)
  have e : algebraMap (𝓞 k) k X = x * D ^ (n+1) := by
    rw [show X = t * d ^ n from rfl,map_mul,map_pow,dx,pow_succ]
    unfold D
    ring
  have b : ∀ᶠ v : Pl k in cofinite, ∃ u : 𝓞 k, u ^ (n+1) - X ∈ v.asIdeal := by
    filter_upwards [places] with v h
    obtain ⟨u,g⟩ := h
    refine loc v (n+1) hN X (D*u) ?_
    change v.valuation k (_ - algebraMap (𝓞 k) k X) < _
    rw [e,mul_pow,mul_comm x,← mul_sub,map_mul,map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (v.valuation_le_one d) _)) g
  obtain ⟨y,u⟩ := integral_power a hN prim b
  have hd : D ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff _ _).not.mpr
    (nonZeroDivisors.ne_zero r)
  have hn : algebraMap k F D ^ (n+1) ≠ 0 :=
    pow_ne_zero _ (map_ne_zero_iff _ (algebraMap k F).injective |>.mpr hd)
  refine ⟨y / algebraMap k F D,?_⟩
  rw [div_pow,div_eq_iff hn,u,← map_pow,← map_mul,← e]

end WeilDescent.Arithmetic
end ReturnComparison.Gaussian
