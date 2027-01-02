import Gaussian.IntegerCriterion

/-! Failure of first-return accuracy would exclude a single finite family
of integer tests uniformly over all auxiliary systems. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives AbelianMotives.BaseExistence₄ Independent
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Integers (Cover Realisation)
open Grand (Arith)

theorem barrier {Λ : Lin} [World Λ] [Integers.Large Λ] [Sheaves Λ] [Places Λ]
    {Z : Flow} {Θ : Integers.Theta Λ} {D : Cover Θ Z}
    [Sheaves L] [Places L] {R : Realisation D L} {γ : Z →ₜ* GalQ}
    (s : Spread Θ Θ.primes) (t : Tied A R.curve γ) (fail : ¬ Accurate γ R A) :
    ∃ w : Finset (ℕ → ℤ), (∀ a ∈ w, (integerDiag a).Admissible) ∧
      ∀ (T : Trial A) (M : Mx A) (H : Mx T.C), ¬ shared (matrixRuleMap M T.f) H w := by
  obtain ⟨x,ε,n,p,k⟩ := matrix_gap s t fail
  obtain ⟨w,c,j⟩ := tests_for n
  refine ⟨w,c,fun T M H g => ?_⟩
  obtain ⟨b,d⟩ := j g
  have q := k T M H b 1
  rw [pow_one,d,Nat.cast_one,one_mul] at q
  exact p.not_ge q

theorem from_trials (B : Base)
    (h : ∀ w : Finset (ℕ → ℤ), (∀ a ∈ w, (integerDiag a).Admissible) →
      ∃ (T : Trial B.zones) (H : Mx T.C), shared (matrixRuleMap B.mx T.f) H w) :
    ExactBase B := by
  have := B.ground.large
  by_contra d
  obtain ⟨w,c,j⟩ := barrier B.spread B.tied d
  obtain ⟨T,H,k⟩ := h w c
  exact j T B.mx H k

end ScalarActions
end ReturnComparison.Gaussian
