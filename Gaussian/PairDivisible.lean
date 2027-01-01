import Gaussian.TimeCharacter

/-! A consequence for every integral grading on Hecke characters.
No normalisation of a time splitting is used. -/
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

variable {T : (V →ₜ* Circle) →* HCh K} {R : HCh K →* (V →ₜ* Circle)}

theorem pair_divisible (h : W.IsWeil) (t : ∀ z, W.gal (φ z) = D.gal z)
    (q : Surjective φ) (p : IsProperMap φ) (k : KilledBelow D φ)
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (r : Pairing S φ V i T R)
    (χ : HCh K) (n : ℕ) (b : 0 < n) : ∃ l, T (R χ) = χ * l ^ n := by
  obtain ⟨f,e⟩ := time_char S h j χ
  let a : D.Z →ₜ* Time := (ContinuousMonoidHom.fst _ _).comp (S.f : D.Z →ₜ* Time × A)
  obtain ⟨l,y⟩ := full_descent (D := D) h t q p k i (f.comp ((divide n).comp a))
  refine ⟨l⁻¹,?_⟩
  ext1 x
  obtain ⟨z,rfl⟩ := class_onto (D := D) h q i x
  let v : V := ⟨_,(j z).mp z.2⟩
  let s := (S.f z.val).1
  have u : φ (tick S s) ∈ W.sub i := (j _).mpr (by rw [tick_val];exact one_mem _)
  have g : φ (sec S v.val) ∈ W.sub i := (in_section S j _).mpr v.2
  have w : W.artin i (φ z) =
      W.artin i (φ (tick S s)) * W.artin i (φ (sec S v.val)) := by
    rw [← (h.abelian _ i).mul _ u _ g,← map_mul,tick_sec]
  have m : l (W.artin i (φ z)) = f (divide n s) := y _ z.2
  rw [ContinuousMonoidHom.mul_apply,ContinuousMonoidHom.pow_apply]
  change T (R χ) (W.artin i (φ z)) = χ (W.artin i (φ z)) * (l (W.artin i (φ z)))⁻¹^n
  rw [r.lift _ _ v rfl,r.back,m,inv_pow,← map_pow,divided b,e,w,map_mul]
  rw [mul_right_comm,mul_inv_cancel,one_mul]

end WeilDescent
end ReturnComparison.Gaussian
