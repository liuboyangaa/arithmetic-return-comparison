import Gaussian.ReadoutUnique

/-! Comparison at every place, with independent choices of auxiliary
numbers extensions, prime representatives, completions and local maps. -/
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
    (h : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p)

def ArithmeticChoice (D : Coordinates α) : Prop :=
  ∃ E, ArithmeticCharts E D

theorem readout_exists (k : ArithmeticChoice D) :
    ∃ π : Flow.line × G →ₜ* GalQ, ∀ p, Reads π (finite b R p) := by
  obtain ⟨E,a⟩ := k
  obtain ⟨π,m,rfl,_⟩ := number_level b E
  exact ⟨_,reads_of_level b R m a⟩

include h spin in
theorem normalized_comparison (k : ArithmeticChoice D) (l : ArithmeticChoice D') :
    ∃ g : Spot → Flow.line × G, (∀ v, (g v).1 = 1) ∧
      (∀ t, infinite b S t * g none = g none * infinite b R t) ∧
      ∀ p t, finite b S p t * g p = g p * finite b R p t := by
  obtain ⟨π,a⟩ := readout_exists b R k
  obtain ⟨ρ,c⟩ := readout_exists b S l
  obtain ⟨d,r,_⟩ := readout_unique b R S a c
  obtain ⟨y,z,u⟩ := real_pointwise b R S h
  choose g v e using fun p : Nat.Primes =>
    finite_pointwise b R S h p (spin p) (a p) (transfer_readout r (c p))
  exact ⟨Option.rec y g,fun s => by cases s;exact z;exact v _,u,e⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
