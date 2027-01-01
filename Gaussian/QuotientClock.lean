import Gaussian.NormalizeClock

/-! Application to the actual split field of the original Langlands
record. Second countability is displayed, as it is not a field of
that record. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open GeneralLinearForms.Unique (Cpt)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Classical
open Parameters Realization
variable {W : Candidate} {D : LocalLanglandsTheory.Datum}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  {F : Frames Z} {θ : Z →ₜ* W.W} {p : Nat.Primes}

open GeneralLinearForms.MainStatements₂ (Langlands)

theorem quotient_clock (L : Langlands) [SecondCountableTopology L.Z]
    {φ : L.Z →ₜ* W.W} (h : W.IsWeil) (p : W.IsQuotient L φ) :
    ∃ (A : Cpt) (S : Parameters.Clock (original L).datum A),
      ∀ z, (S.f z).1.toAdd = pos (weight h (φ z)) := by
  have := L.separated
  obtain ⟨C,k,⟨f⟩⟩ := L.split
  have := isCompact_iff_compactSpace.mp k
  let A : Cpt := { G := C }
  obtain ⟨S,r,_,_⟩ := normalize_clock f h (original_link L p) p.onto
  exact ⟨A,S,r⟩

theorem quotient_with_clock (L : Langlands)
    {φ : L.Z →ₜ* W.W} (h : W.IsWeil) (p : W.IsQuotient L φ)
    {B : Cpt}
    (P : Parameters.Clock (original L).datum B) (z : (original L).datum.Z) :
    (P.f z).1.toAdd = pos (weight h (φ z)) := by
  obtain ⟨c,_,u⟩ := weight_slope P h (φ := φ) p.onto
  obtain ⟨s,_,_,r⟩ := one_test (original L).datum ⟨2,Nat.prime_two⟩
  have b := first_degree (original L).datum s r
  have w := (u ((original L).datum.w s.p _ * (original L).datum.s s.p s.c)).symm.trans
    (local_time h (original_link L p) _ _ s.c b)
  rw [P.modulus _ _ _ _ b] at w
  have x : ((-1 : ℤ) : ℝ) * Real.log s.p ≠ 0 := by
    have y : 1 < (s.p.val : ℝ) := by exact_mod_cast s.p.property.one_lt
    exact mul_ne_zero (by norm_num) (Real.log_pos y).ne'
  have d := mul_left_cancel₀ x (w.trans (mul_one _).symm)
  exact ((u z).trans (by rw [d,mul_one])).symm

end WeilDescent
end ReturnComparison.Gaussian
