import Gaussian.TransferTime

/-! A compact character on one side matches a general degree-one
character on the other. Its restriction to compact subgroups suffices
to detect a common finite exponent after subtracting the time part. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]


theorem circle_of_one (χ : positive G) (h : χ.val 1 = 1) :
    ∃ ξ : G →ₜ* Circle, χ = circlePositive ξ := by
  obtain ⟨d,ρ,rfl⟩ := exists_rep χ
  change (ρ 1).val.trace = 1 at h
  have b : d = 1 := by simpa using h
  subst d
  obtain ⟨ξ,k⟩ := det_circle ρ
  refine ⟨ξ,Subtype.ext (funext fun x => ?_)⟩
  change (ρ x).val.trace = (ξ x : ℂ)
  rw [k,Matrix.det_fin_one]
  simp [Matrix.trace]

theorem transfer_line {e : Matching D D' baseQ} (a : Parameters.Preserves e)
    (η : RationalGroup D →ₜ* Circle) :
    ∃ ξ : RationalGroup D' →ₜ* Circle, e (circlePositive η) = circlePositive ξ := by
  apply circle_of_one
  rw [rank_agrees (a _)]
  change (η 1 : ℂ) = 1
  rw [map_one,Circle.coe_one]

theorem compact_exponent (u : FiniteCharacters B) (ξ : RationalGroup D' →ₜ* Circle) :
    ∃ n : ℕ, n ≠ 0 ∧ circlePositive ξ ^ n =
      circlePositive ((ξ.comp (baseTick T)).comp (baseTime T)) ^ n := by
  obtain ⟨n,h,p⟩ := u (ξ.comp (baseSection T))
  refine ⟨n,h,Subtype.ext (funext fun x => ?_)⟩
  have t : ξ (baseSection T (basePart T x)) ^ n = 1 := p _
  change (ξ x : ℂ)^n = (ξ (baseTick T (baseTime T x)) : ℂ)^n
  rw [← Circle.coe_pow,← Circle.coe_pow]
  apply congrArg
  conv_lhs => rw [← base_split T x,map_mul,mul_pow,t,mul_one]
  rfl

end WeilDescent
end ReturnComparison.Gaussian
