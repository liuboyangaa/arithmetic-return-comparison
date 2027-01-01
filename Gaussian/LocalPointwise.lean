import Gaussian.NumberLevel

/-! Strict comparison up to time-zero conjugacy for fully independent
local coordinates, first with a common arithmetic readout. -/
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
open GaussianFoundations.Lie QuaternionForms.Spin QuaternionForms.Cone
open ShtukaTheory QuaternionForms.Weil QuaternionForms.Weil.Numbers
namespace Coordinates
variable {D D' : Coordinates α} {E : α.Extension (.prod GalQ)}

variable [α.Integral] (b : β.Extends α i (.fst _ G))
    (R : D.Choices β i) (S : D'.Choices β i) [AlgClosed L]
    (h : α.Hypothesis)

include h in
theorem real_pointwise :
    ∃ y : Flow.line × G, y.1 = 1 ∧ ∀ t, infinite b S t * y = y * infinite b R t :=
  all_real b (D.above none) (D'.above none) (R none) (S none)
    (h.injective (S none) (D'.above _) h.infinity)
    D.pin_image D'.pin_image D.real_image D'.real_image

include h in
theorem finite_pointwise (p : Nat.Primes) (spin : α.HasSpin p)
    {π : Flow.line × G →ₜ* GalQ} (a : Reads π (finite b R p)) (a' : Reads π (finite b S p)) :
    ∃ y : Flow.line × G, y.1 = 1 ∧ ∀ t, finite b S p t * y = y * finite b R p t := by
  obtain ⟨g,γ,z,k,m⟩ := all_finite b p (D.above p) (D'.above p) (R p) (S p)
    (h.injective (S p) (D'.above _) spin)
    (w := D.adic p) (z := D'.adic p)
    ⟨D.rotation p,D.time_degree p⟩ ⟨D'.rotation p,D'.time_degree p⟩
  have t : T2Space (Flow.line × G) := (observation β (.id L)).isEmbedding.t2Space
  have : T2Space G := (Continuous.isClosedEmbedding
    (continuous_const.prodMk continuous_id : Continuous (fun g : G => ((1 : Flow.line),g)))
    (fun a c v => congrArg Prod.snd v)).isEmbedding.t2Space
  exact cancel_arithmetic a a' (fun v u => positive_degree b R p (v,u)) z k m

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
