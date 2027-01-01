import Gaussian.SimpleTable

/-! Equal means for finite complex combinations of simple traces.
Only the two correspondences and finiteness on the source are used. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters
open Spectrum (positive of_rep exists_rep)
open MeasureTheory
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

open GeneralLinearForms.Unique (tr IrrOn)
open GeneralLinearForms.Unique.ClassesP (integral_irr)
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ν : Measure B) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

def MatchValues (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    (f : A → ℂ) (g : B → ℂ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ x y, S.frobenius p x → T.frobenius p y → f x = g y

abbrev TraceSpan (A : Cpt) :=
  Submodule.span ℂ {f | ∃ (n : ℕ) (ρ : Rep A n), IrrOn Set.univ ρ ∧ tr ρ = f}

theorem span_transfer (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters A) {f : A → ℂ} (m : f ∈ TraceSpan A) :
    Continuous f ∧ ∃ g, Continuous g ∧ MatchValues S T f g ∧
      (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  obtain ⟨e,p,_⟩ := unique_comparison h l
  induction m using Submodule.span_induction with
  | mem f a =>
    obtain ⟨n,ρ,k,rfl⟩ := a
    obtain ⟨d,σ,r,w,t⟩ := simple_table S T l p u ρ k
    refine ⟨ρ.continuous.subtype_val.matrix_trace,tr σ,σ.continuous.subtype_val.matrix_trace,?_,?_⟩
    · filter_upwards [(table_iff S T h l ⟨n,ρ,rfl⟩ ⟨d,σ,rfl⟩).mp w] with q j x y b c
      simpa only [pow_one] using j x y b c 1
    · rw [integral_irr μ k,integral_irr ν r,t]
  | zero =>
    exact ⟨continuous_const,0,continuous_const,Eventually.of_forall fun _ _ _ _ _ => rfl,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨c,X,C,s,d⟩ := a
    obtain ⟨r,Y,R,t,k⟩ := b
    refine ⟨c.add r,X+Y,C.add R,?_,?_⟩
    · filter_upwards [s,t] with q v w g i j z
      exact congrArg₂ (· + ·) (v g i j z) (w g i j z)
    · simp only [Pi.add_apply]
      rw [integral_add (ClassesP.integrable μ c) (ClassesP.integrable μ r),
        integral_add (ClassesP.integrable ν C) (ClassesP.integrable ν R),d,k]
  | smul t _ _ a =>
    obtain ⟨c,X,C,s,d⟩ := a
    refine ⟨c.const_smul t,t • X,C.const_smul t,?_,?_⟩
    · filter_upwards [s] with q v g i j z
      exact congrArg (t • ·) (v g i j z)
    · simp only [Pi.smul_apply,integral_smul,d]

end WeilDescent
end ReturnComparison.Gaussian
