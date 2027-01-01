import Gaussian.ClosureTime

/-! The exact stabiliser clause, strengthened by a unique spot
for each periodic subgroup of the closure. -/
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

def PeriodGroup (β : Translations L (Flow.line × G)) (U : Subgroup (Flow.line × G)) :
    Prop :=
  U ≠ ⊥ ∧ ∃ (E : Type) (_ : OpField E) (z : Special L E), β.periods z = U

theorem orbit_iff (U : Subgroup (Flow.line × G)) :
    PeriodGroup β U ↔ ∃ s : Spot, ∃ g, U = orbit b R s g := by
  constructor
  · rintro ⟨n,E,y,z,rfl⟩
    exact periodic b R n
  · rintro ⟨s,g,rfl⟩
    exact ⟨orbit_large b R s g,_,_,β.shift g ((R s).place b),rfl⟩

theorem unique_label {U : Subgroup (Flow.line × G)} (k : PeriodGroup β U) :
    ∃! s : Spot, ∃ g, U = orbit b R s g := by
  obtain ⟨s,g,rfl⟩ := (orbit_iff b R U).mp k
  refine ⟨s,⟨g,rfl⟩,fun t m => ?_⟩
  obtain ⟨r,l⟩ := m
  apply Spot.periods_injective
  change (t.periods : Set ℝ) = s.periods
  rw [← orbit_time b R s g,← orbit_time b R t r,l]

theorem stabilisers (U : Subgroup (Flow.line × G)) :
    PeriodGroup β U ↔ ∃ g, range (fun t => g * infinite b R t * g⁻¹) = U ∨
      ∃ p, range (fun t => g * finite b R p t * g⁻¹) = U := by
  rw [orbit_iff b R U]
  simp only [← orbit_infinite,← orbit_finite,SetLike.coe_set_eq]
  constructor
  · rintro ⟨_|p,g,rfl⟩
    · exact ⟨g,.inl rfl⟩
    · exact ⟨g,.inr ⟨p,rfl⟩⟩
  rintro ⟨g,e|⟨p,e⟩⟩
  · exact ⟨none,g,e.symm⟩
  · exact ⟨p,g,e.symm⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
