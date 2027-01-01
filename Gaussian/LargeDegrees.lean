import Gaussian.RationalOrder

/-! Cofinal layers of prescribed degree divisibility. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}


open GaussianFoundations.Motives.Fields Module

theorem totient_multiple (n : ℕ) (h : n ≠ 0) : n ∣ (n*n).totient := by
  have k := Nat.totient_gcd_mul_totient_mul n n
  rw [Nat.gcd_self,mul_assoc] at k
  rw [mul_left_cancel₀ (Nat.totient_pos.mpr (Nat.pos_of_ne_zero h)).ne' k]
  exact dvd_mul_left _ _

theorem degree_divides (j : E →+* F) : finrank ℚ E ∣ finrank ℚ F := by
  let := j.toAlgebra
  have : IsScalarTower ℚ E F := .of_algebraMap_eq' (Subsingleton.elim ..)
  exact ⟨finrank E F,(Module.finrank_mul_finrank ℚ E F).symm⟩

theorem large_layers (n : ℕ) (h : n ≠ 0) : ∀ᶠ j : ℕ in atTop, n ∣ finrank ℚ (GaussianFoundations.Motives.Fields.layer j) := by
  have : NeZero (n*n) := ⟨mul_ne_zero h h⟩
  let L := CyclotomicField (n*n) ℚ
  let f := (IsAlgClosed.lift : L →ₐ[ℚ] Qbar).toRingHom
  filter_upwards [NumberFieldEmbedding.eventually_factors f] with j b
  obtain ⟨g,_⟩ := b
  apply dvd_trans _ (degree_divides g)
  have k (T : Type) [Field T] [CharZero T] (A : Algebra ℚ T)
      (u : @IsCyclotomicExtension {n*n} ℚ T _ _ A) : IsCyclotomicExtension {n*n} ℚ T := by
    have e : A = (inferInstance : Algebra ℚ T) := Subsingleton.elim ..
    rw [e] at u
    exact u
  have : IsCyclotomicExtension {n*n} ℚ L := k L _ (CyclotomicField.isCyclotomicExtension (n*n) ℚ)
  rw [IsCyclotomicExtension.Rat.finrank (n*n) L]
  exact totient_multiple n h

end WeilDescent
end ReturnComparison.Gaussian
