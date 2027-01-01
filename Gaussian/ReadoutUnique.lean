import Gaussian.PairedLevel

/-! A unique global conjugator, even for readouts coming from
independently chosen numbers towers and independent local charts. -/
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
variable {Z : Flow} {r : Flow.line × G →ₜ* Z} {χ : Z →ₜ* GalQ}
open GaussianFoundations.Motives (IsFrobenius eventually_inertia_subset)
open GaussianFoundations.Motives.Conductors Filter MeasureTheory


variable [α.Integral] (b : β.Extends α i (.fst _ G))
    (R : D.Choices β i) (S : D'.Choices β i)

theorem readout_unique {π ρ : Flow.line × G →ₜ* GalQ}
    (k : ∀ p, Reads π (finite b R p)) (l : ∀ p, Reads ρ (finite b S p)) :
    ∃! a : GalQ, ∀ z, ρ z * a = a * π z := by
  obtain ⟨Z,r,m,χ,ψ,s,e,f⟩ := paired_level b π ρ
  subst π
  subst ρ
  obtain ⟨a,h,n⟩ := common_level m.X
    (fun p => level_tests b R m p (k p))
    (fun p => level_tests b S m p (l p))
  exact ⟨a,fun z => h (r z),fun w u => n w (s.forall.mpr u)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [α.Integral] in
theorem transfer_readout {π ρ : Flow.line × G →ₜ* GalQ} {a : GalQ}
    (k : ∀ z, ρ z * a = a * π z) {p : Nat.Primes}
    {u : (WeilGroup p × S3) →ₜ* Flow.line × G} (l : Reads ρ u) :
    Reads π u := by
  obtain ⟨ι,e⟩ := l
  refine ⟨ι.comp a,fun t y => ?_⟩
  change _ = PadicAbsoluteGaloisGroup.restrict (ι.comp a) (WeilGroup.gal t)
  rw [restrict_comp]
  change _ = a⁻¹ * res ι t * a
  rw [← e,mul_assoc,k,inv_mul_cancel_left]

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
