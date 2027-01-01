import Gaussian.RealizeDatum

/-! Existence of an actual Datum with these underlying groups and
maps, independently of any automorphic comparison hypothesis. -/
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
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (d : δ.Extends α j (.fst _ H))
    (R : D.Choices β i) (S : D'.Choices δ j) [AlgClosed L] [AlgClosed J]
    (h : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p)
    {π : Flow.line × G →ₜ* GalQ} {ρ : Flow.line × H →ₜ* GalQ}

open ReturnComparison.Gaussian.Realization

def Presents (F : Frames (Flow.line × G)) (b : β.Extends α i (.fst _ G))
    (R : D.Choices β i) (π : Flow.line × G →ₜ* GalQ) : Prop :=
  F.π = π ∧ F.adic = finite b R ∧ F.real = infinite b R

omit [AlgClosed L] in
theorem frames (a : ∀ p, Reads π (finite b R p)) :
    ∃ F, Presents F b R π := by
  have q := a
  choose ι k using q
  obtain ⟨e,c⟩ := arch_conj b R a
  have onto : Surjective π := fun g =>
    let ⟨x,_,w⟩ := readout_onto b R a g
    ⟨x,w⟩
  exact ⟨⟨π,onto,finite b R,infinite b R,ι,e,k,arch_trivial b R π,c⟩,rfl,rfl,rfl⟩

include h in
theorem framed_closure :
    ∃ (D : Coordinates α) (R : D.Choices β i) (F : Frames (Flow.line × G)),
      ArithmeticChoice D ∧ Presents F b R F.π ∧
        α.Decomposes β i F.real F.adic := by
  obtain ⟨E,D,k⟩ := arithmetic_charts h
  obtain ⟨R⟩ := choices b D
  obtain ⟨π,m⟩ := readout_exists b R ⟨E,k⟩
  obtain ⟨F,_,e,r⟩ := frames b R m
  exact ⟨D,R,F,⟨E,k⟩,⟨rfl,e,r⟩,by rw [e,r];exact decomposes _ _⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
