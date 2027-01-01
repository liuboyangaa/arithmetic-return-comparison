import Gaussian.ClosureFactors

/-! The same coordinates compute the character of any unitary
representation at any given quotient level and every localisation.
The character equations are on the whole local groups. -/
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
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : Representation ℂ G V}

theorem trace_at {Z : Flow} {d : Flow.line × G →ₜ* Z} (l : Translations.Level α β i d)
    {ρ : Zeros.URep Z} (t : ∀ y, ρ.char (d y) = (π y.2).trace ℂ V)
    (s : Spot) (m : Localisation l.X (D.top s).M) (z) :
    ρ.char (m.r z) = (π (mapAt b R s z).2).trace ℂ V := by
  obtain ⟨u,_,k⟩ := (R s).level l m
  rw [← t]
  change _ = ρ.char (d ((R s).ι z))
  rw [k,ρ.char_comm,inv_mul_cancel_left]

theorem trace_finite {Z : Flow} {d : Flow.line × G →ₜ* Z} (l : Translations.Level α β i d)
    {ρ : Zeros.URep Z} (t : ∀ y, ρ.char (d y) = (π y.2).trace ℂ V)
    (p : Nat.Primes) (m : Localisation l.X (D.top p).M) (z) :
    ρ.char (m.r z) = (π (finite b R p (D.adic p z)).2).trace ℂ V := by
  simpa [finite] using trace_at b R l t p m z

theorem trace_infinite {Z : Flow} {d : Flow.line × G →ₜ* Z} (l : Translations.Level α β i d)
    {ρ : Zeros.URep Z} (t : ∀ y, ρ.char (d y) = (π y.2).trace ℂ V)
    (m : Localisation l.X (D.top none).M) (z) :
    ρ.char (m.r z) = (π (infinite b R (D.real z)).2).trace ℂ V := by
  simpa [infinite] using trace_at b R l t none m z

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
