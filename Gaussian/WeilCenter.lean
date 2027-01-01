import Gaussian.WeilCompactCenter

/-! The central subgroup over the identity of Galois has no
nontrivial norm-one elements. -/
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
open scoped Classical

theorem central_power (h : W.IsWeil) (g : W.gal u = 1) (c : Central W u)
    (m : pos (W.artin (algebraMap ℚ Qbar) u) = 0) (i : F →+* Qbar)
    {n : ℕ} (r : n ≠ 0) :
    ∃ x : Class ℚ, pos x = 0 ∧ W.artin i u = inc (algebraMap ℚ F) x ^ n := by
  have t : 0 < finrank ℚ F := finrank_pos
  obtain ⟨j,⟨f,e⟩,b⟩ := ((NumberFieldEmbedding.eventually_factors i).and
    (large_layers (finrank ℚ F * n) (mul_ne_zero t.ne' r))).exists
  let K := GaussianFoundations.Motives.Fields.layer j
  let := f.toAlgebra
  have : IsScalarTower ℚ F K := .of_algebraMap_eq' (Subsingleton.elim ..)
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  have a : n ∣ finrank F K := by
    rw [← Nat.mul_dvd_mul_iff_left t,Module.finrank_mul_finrank]
    exact b
  obtain ⟨x,d,p⟩ := rational_source h g c m (algebraMap K Qbar)
  have y := central_down (E := F) h g c p
  obtain ⟨k,q⟩ := a
  refine ⟨x^k,by rw [pos_pow,d,mul_zero],?_⟩
  rw [← e,map_pow,← pow_mul,mul_comm k,← q]
  exact y

theorem compact_center (h : W.IsWeil) (g : W.gal u = 1) (c : Central W u)
    (m : pos (W.artin (algebraMap ℚ Qbar) u) = 0) : u = 1 := by
  apply h.limit
  intro L _ _ j
  refine ⟨neutral_sub g _,class_ext fun χ => ?_⟩
  obtain ⟨n,t,k⟩ := bounded_order (χ.comp (inc (algebraMap ℚ L)))
  obtain ⟨x,b,d⟩ := central_power h g c m j t
  rw [d,map_pow,map_one]
  exact congrArg (fun z : Circle => (z : ℂ)) (k x b)

end WeilDescent
end ReturnComparison.Gaussian
