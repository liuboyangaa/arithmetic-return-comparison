import Gaussian.UniqueOrientation
import Gaussian.LocalTransport
import Gaussian.PointedComparison

/-! No conjecture is required to compare the two decoded interfaces
constructed over a single base. -/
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

omit [AlgClosed L] in
theorem Presents.reads (u : Presents F b R F.π) : ∀ p, Reads F.π (finite b R p) := by
  rw [← u.2.1]
  exact fun p => ⟨F.emb p,F.sees p⟩

include h spin in
theorem compare_frames (a : ArithmeticChoice D) (c : ArithmeticChoice D')
    (u : Presents F b R F.π) (v : Presents B d S B.π) :
    ∃ (f : L →ₒ J) (A : Relates B F),
      (∀ t, f (i t) = j t) ∧ Transports β δ f A.q ∧
        (∀ p, (A.r p).1 = 1) ∧ A.b.1 = 1 := by
  obtain ⟨f,w,g,l,k,s,⟨t,o,m⟩,_⟩ := all_diagrams b d R S h spin a c
    (Presents.reads b R u) (Presents.reads d S v)
  have e {x y z : Flow.line × G} (r : x * z = z * y) : z⁻¹ * x = y * z⁻¹ := by
    rw [← mul_left_inj z, mul_assoc,r,inv_mul_cancel_right,inv_mul_cancel_left]
  let A : Relates B F :=
    { q := w
      lies := s
      r := fun p => (g p)⁻¹
      finite := fun p x => by rw [u.2.1,v.2.1]; exact e (m p x)
      b := (g none)⁻¹
      arch := fun x => by rw [u.2.2,v.2.2]; exact e (o x) }
  exact ⟨f,A,l,k,fun p => by simp [A,t],by simp [A,t]⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
