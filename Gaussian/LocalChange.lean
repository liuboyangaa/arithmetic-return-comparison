import Gaussian.Reparametrize

/-! Changing all local choices allows only a change of the local
group coordinates, uniquely determined by a given image conjugator.
The arithmetic degree of the finite Weil group is preserved. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
open QuaternionForms.Cone QuaternionForms.Spin
variable {D : Coordinates α}
namespace Coordinates
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)

variable {D' : Coordinates α} (S : D'.Choices β i)
variable [AlgClosed L] (h : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p)
include h spin

theorem real_change :
    ∃ y : Flow.line × G, y.1 = 1 ∧ ∃! e : WeilReal ≃ₜ* WeilReal,
      ∀ t, infinite b S t = y * infinite b R (e t) * y⁻¹ := by
  obtain ⟨y,l,k⟩ := label_infinite b R S
  exact ⟨_,l,reparametrize (closed_images b R h spin).1 (closed_images b S h spin).1 k⟩

theorem finite_change (p : Nat.Primes) :
    ∃ y : Flow.line × G, y.1 = 1 ∧ ∃! e : (WeilGroup p × S3) ≃ₜ* (WeilGroup p × S3),
      (∀ t, finite b S p t = y * finite b R p (e t) * y⁻¹) ∧
      ∀ t, WeilGroup.deg (e t).1 = WeilGroup.deg t.1 := by
  obtain ⟨y,l,k⟩ := label_finite b R S p
  obtain ⟨a,m,u⟩ := reparametrize ((closed_images b R h spin).2 p)
    ((closed_images b S h spin).2 p) k
  refine ⟨_,l,a,⟨m,fun t => ?_⟩,fun w r => u w r.1⟩
  have r := positive_degree b S p t
  rw [m,Prod.fst_mul,Prod.fst_mul,Prod.fst_inv,l,one_mul,inv_one,mul_one,
    positive_degree] at r
  exact_mod_cast mul_right_cancel₀ (log_prime_pos p).ne' r

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
