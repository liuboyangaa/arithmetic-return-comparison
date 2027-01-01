import GaussianModel.QuaternionForms.LocalFactors.Statements.LocalTheorems
import Gaussian.CancelWeil

/-! Arithmetic coordinates can be chosen on every original base,
simultaneously for all primes and without specifying a closure.
The additional requirement mentions one numbers tower only. -/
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

def ArithmeticAt (E : α.Extension (.prod GalQ)) (D : Coordinates α) (p : Nat.Primes) : Prop :=
  ∃ (l : Localisation E (D.top p).M) (ι : Qbar →ₐ[ℚ] PadicAlgCl p),
    ∀ t, (l.r t).val.2 = res ι (D.adic p t).1

def ArithmeticCharts (E : α.Extension (.prod GalQ)) (D : Coordinates α) : Prop :=
  E.IsNumbers ∧ ∀ p, ArithmeticAt E D p

theorem normalize [α.Integral] (D : Coordinates α) (k : E.IsNumbers) :
    ∃ D' : Coordinates α, D'.place = D.place ∧ ArithmeticCharts E D' := by
  choose w a r u e _ using fun p : Nat.Primes =>
    k.exists_product (D.top p) ((D.top p).localisation E) (D.above p)
  exact ⟨{ D with adic := w,rotation := r,adic_image := u },rfl,k,fun p =>
    ⟨(D.top p).localisation E,a p,e p⟩⟩

theorem arithmetic_charts [α.Integral] (h : α.Hypothesis) :
    ∃ (E : α.Extension (.prod GalQ)) (D : Coordinates α), ArithmeticCharts E D := by
  obtain ⟨E,e⟩ := h.numbers
  obtain ⟨D⟩ := coordinates h
  obtain ⟨D',_,a⟩ := normalize D (show E.IsNumbers from e)
  exact ⟨E,D',a⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
