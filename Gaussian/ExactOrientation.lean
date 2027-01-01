import Gaussian.ForcedOrientation

/-! One generator at a time turns the fixed-field criterion into a
criterion for the whole family of fields. -/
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

theorem alignment (l : D.IsLanglands) (r : D'.IsLanglands) : S.Aligned := by
  intro t
  let F := IntermediateField.adjoin ℚ {t}
  have dim : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral t)
  have : NumberField F := ⟨⟩
  let e : F →+* Qb := F.val.toRingHom
  let v : F := ⟨t,IntermediateField.mem_adjoin_simple_self _ _⟩
  have z := S.forced (l F e) (r F e) 1
  rw [map_one,mul_one,Datum.emb,Datum.emb,map_one] at z
  exact DFunLike.congr_fun z v

theorem exact_criterion (h : D'.IsLanglands) : D.IsLanglands ↔ S.Aligned :=
  ⟨fun l => S.alignment l h,fun a => (S.langlands_iff a).mpr h⟩

end Similar
end Parameters

end ReturnComparison.Gaussian
