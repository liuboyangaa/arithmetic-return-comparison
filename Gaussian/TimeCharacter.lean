import Gaussian.ClassPairing

/-! Restriction loses only a divisible time character. The time of
a section defined using a different splitting need not be compared. -/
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

theorem pair_retract (r : Pairing S φ V i T R) (χ : V →ₜ* Circle) :
    R (T χ) = χ := by
  ext1 x
  rw [r.back,r.lift χ _ x (by rw [sec_val])]

def divide (n : ℕ) : Time →ₜ* Time :=
  ⟨MonoidHom.mk' (fun a : Time => Multiplicative.ofAdd (a.toAdd / n))
    (fun a b => by rw [toAdd_mul,add_div];rfl),
   (continuous_id (X := ℝ)).div_const _⟩

theorem divided {n : ℕ} (l : 0 < n) (t : Time) : divide n t ^ n = t := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,nsmul_eq_mul]
  change (n : ℝ) * (t.toAdd / n) = t.toAdd
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr l.ne')

theorem time_char (h : W.IsWeil)
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V)
    (χ : HCh K) : ∃ f : Time →ₜ* Circle, ∀ t, f t = χ (W.artin i (φ (tick S t))) := by
  have b (t) : tick S t ∈ above (D := D) φ i :=
    (j _).mpr (by rw [tick_val];exact V.one_mem)
  let a : Time →ₜ* above (D := D) φ i :=
    ⟨(tick S).toMonoidHom.codRestrict _ b,(tick S).continuous.subtype_mk _⟩
  exact ⟨χ.comp ((toClass (D := D) h φ i).comp a),fun _ => rfl⟩

end WeilDescent
end ReturnComparison.Gaussian
