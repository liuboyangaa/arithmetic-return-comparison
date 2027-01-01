import Gaussian.PairingAction

/-! The integral gradings occurring in St_weil are insensitive
to any of the divisible time characters. -/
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

theorem grading_constant {C : Type} [CommGroup C] (m : C → ℤ)
    (a : ∀ x y, m (x*y) = m x + m y) {x y : C}
    (p : ∀ n : ℕ, 0 < n → ∃ z, y = x * z ^ n) : m y = m x := by
  let u := (m y - m x).natAbs
  have d (n : ℕ) (b : 0 < n) : (n : ℤ) ∣ m y - m x := by
    obtain ⟨z,e⟩ := p n b
    let f : C →* Multiplicative ℤ := MonoidHom.mk' (fun x => .ofAdd (m x)) a
    have c : m (z ^ n) = n • m z := f.map_pow z n
    exact ⟨m z,by rw [e,a,c,nsmul_eq_mul,add_sub_cancel_left]⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (d _ (Nat.succ_pos u)) (Nat.lt_succ_self u))

def grade (T : (V →ₜ* Circle) →* HCh K) (m : HCh K → ℤ)
    (η : CircleCharacters V) : ℤ :=
  if l : Continuous η then m (T ⟨η,l⟩) else 0

theorem grade_val (m : HCh K → ℤ) (η : V →ₜ* Circle) :
    grade T m η.toMonoidHom = m (T η) := dite_eq_left η.continuous

theorem grade_action [V.Normal] (h : W.IsWeil) (q : Surjective φ)
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V) (r : Pairing S φ V i T R)
    (g : A) (σ : Gal(K/ℚ)) (a : W.act (φ (sec S g)) i = i.comp σ.toRingEquiv.toRingHom)
    (m : HCh K → ℤ) (η : V →ₜ* Circle) :
    grade T m (act g η.toMonoidHom) = m (mv σ (T η)) := by
  obtain ⟨ξ,u,v⟩ := pairing_action S h q j r g σ a η
  rw [u,grade_val,v]

end WeilDescent
end ReturnComparison.Gaussian
