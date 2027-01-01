import Gaussian.CompareFrames
import Gaussian.OverData

/-! A single automorphic realization over the base suffices for each
closure with any of the arithmetic local charts and readout. -/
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

open LocalLanglandsTheory
variable {F : Frames (Flow.line × G)} {B : Frames (Flow.line × H)}

def Receives (d : δ.Extends α j (.fst _ H)) (S : D'.Choices δ j)
    (ρ : Flow.line × H →ₜ* GalQ) (N : Datum) : Prop :=
  ∃ B : Frames (Flow.line × H), Presents B d S ρ ∧ B.datum = N

include h spin in
theorem one_suffices (a : ArithmeticChoice D) (c : ArithmeticChoice D')
    (u : Presents F b R F.π) (l : F.datum.IsLanglands)
    (r : ∀ p, Reads ρ (finite d S p)) :
    ∃! N : Datum, Receives d S ρ N ∧ N.IsLanglands := by
  obtain ⟨B,k⟩ := frames d S r
  obtain ⟨_,A,_⟩ := compare_frames b d R S h spin a c u (B := B) ⟨rfl,k.2⟩
  have e : Receives d S ρ = OverData B := by
    funext N
    apply propext
    unfold Receives OverData Presents
    rw [k.1,k.2.1,k.2.2]
    simp only [and_assoc]
  rw [e]
  exact unique_datum A l

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
