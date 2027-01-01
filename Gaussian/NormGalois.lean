import Gaussian.WeilHilbert

/-! The norm on idèle classes uses the inverse automorphism. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal HCh mv Types St_weil)
open GaussianFoundations GaussianFoundations.Ideles
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W} {V : Subgroup A}

open SteinbergRankThree (classNorm classNorm_mk adeleNorm_adeleMap)

theorem norm_inc_auto {F : Type} [Field F] [NumberField F] (f : K →+* F) (b : Bijective f)
    (x : Class K) : classNorm f (inc f x) = x := by
  let := f.toAlgebra
  have a : Module.finrank K F = 1 := Module.finrank_of_bijective_algebraMap b
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  rw [inc_mk,classNorm_mk]
  refine congrArg _ (Units.ext ?_)
  exact (adeleNorm_adeleMap (K := K) (F := F) y.val).trans (by rw [a,pow_one])

theorem norm_auto (σ : Gal(K/ℚ)) (x : Class K) :
    classNorm σ.toRingEquiv.toRingHom x = inc (σ⁻¹).toRingEquiv.toRingHom x := by
  have b : inc σ.toRingEquiv.toRingHom (inc (σ⁻¹).toRingEquiv.toRingHom x) = x := by
    rw [← inc_comp, show σ.toRingEquiv.toRingHom.comp (σ⁻¹).toRingEquiv.toRingHom = .id K from
      RingHom.ext σ.apply_symm_apply,inc_id]
  exact (congrArg _ b.symm).trans (norm_inc_auto _ σ.bijective _)

theorem norm_galois (h : W.IsWeil) {w u : W.W} (σ : Gal(K/ℚ))
    (a : W.act w i = i.comp σ.toRingEquiv.toRingHom) (b : u ∈ W.sub i) :
    classNorm σ.toRingEquiv.toRingHom (W.artin i u) = W.artin i (w⁻¹ * u * w) := by
  rw [norm_auto,← coordinate_change h _ (σ⁻¹).surjective (act_inverse a) b,inv_inv]

end WeilDescent
end ReturnComparison.Gaussian
