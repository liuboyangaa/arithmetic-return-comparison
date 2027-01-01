import Gaussian.PairDivisible

/-! Conjugation downstairs is inverse transport under the idèle
class norm. No choice of local labelling enters. -/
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

open GeneralLinearForms.Unique (act CircleCharacters)
variable {T : (V →ₜ* Circle) →* HCh K} {R : HCh K →* (V →ₜ* Circle)}

theorem pairing_action [V.Normal] (h : W.IsWeil) (q : Surjective φ)
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (r : Pairing S φ V i T R)
    (g : A) (σ : Gal(K/ℚ)) (a : W.act (φ (sec S g)) i = i.comp σ.toRingEquiv.toRingHom)
    (η : V →ₜ* Circle) :
    ∃ ξ : V →ₜ* Circle, act g η.toMonoidHom = ξ.toMonoidHom ∧ mv σ (T η) = T ξ := by
  let f (v : V) : V := MulAut.conjNormal g⁻¹ v
  have e (v : V) : (f v).val = g⁻¹ * v.val * g := by
    change g⁻¹ * v.val * (g⁻¹)⁻¹ = _
    rw [inv_inv]
  have m (z) (v : V) (b : (S.f z).2 = v.val) :
      mv σ (T η) (W.artin i (φ z)) = η (f v) := by
    change T η (SteinbergRankThree.classNorm _ _) = _
    rw [norm_galois h σ a ((j z).mpr (b.symm ▸ v.2)),← map_inv,← map_mul,← map_mul]
    exact r.lift _ _ _ (by rw [map_mul,map_mul,map_inv,sec_val,e];simp [b])
  refine ⟨R (mv σ (T η)),MonoidHom.ext fun v => ?_,?_⟩
  · change η (f v) = R _ v
    rw [r.back,m _ v (by rw [sec_val])]
  · ext1 c
    obtain ⟨z,rfl⟩ := class_onto (D := D) h q i c
    let v : V := ⟨_,(j z).mp z.2⟩
    change mv σ (T η) (W.artin i (φ z)) = T _ (W.artin i (φ z))
    rw [r.lift _ _ v rfl,r.back,m _ v rfl,m _ v (by rw [sec_val])]

end WeilDescent
end ReturnComparison.Gaussian
