import Gaussian.ClosureComparison

/-! Changing the spot representatives, completions, top local
extensions and local coordinates preserves the labelled conjugacy
classes of the images. -/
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

theorem relabel_image (s : Spot) (g : Flow.line × G) :
    ∃ y, orbit b S s g = orbit b R s y := by
  have t := (orbit_iff b S (orbit b S s g)).mpr ⟨s,g,rfl⟩
  obtain ⟨v,z,h⟩ := (orbit_iff b R _).mp t
  have k : s = v := by
    apply Spot.periods_injective
    change (s.periods : Set ℝ) = v.periods
    rw [← orbit_time b S s g,← orbit_time b R v z,h]
  exact ⟨z,k.symm ▸ h⟩

theorem zero_conjugates (s : Spot) :
    ∃ y : Flow.line × G, y.1 = 1 ∧ orbit b S s 1 = orbit b R s y := by
  obtain ⟨g,k⟩ := relabel_image b R S s 1
  refine ⟨(1,g.2),rfl,k.trans ?_⟩
  apply SetLike.coe_injective
  rw [orbit_image,orbit_image]
  apply congrArg range
  funext t
  generalize mapAt b R s t = x
  refine Prod.ext ?_ rfl
  change g.1 * x.1 * g.1⁻¹ = 1 * x.1 * 1⁻¹
  rw [one_mul,inv_one,mul_one]
  apply mul_inv_eq_of_eq_mul
  exact (show ∀ a b : Multiplicative ℝ, a * b = b * a from mul_comm) _ _

theorem label_infinite :
    ∃ y : Flow.line × G, y.1 = 1 ∧ range (infinite b S) =
      range (fun w => y * infinite b R w * y⁻¹) := by
  obtain ⟨y,h,l⟩ := zero_conjugates b R S none
  refine ⟨y,h,?_⟩
  rw [← orbit_infinite b R y,← l]
  simpa using (orbit_infinite b S 1).symm

theorem label_finite (p : Nat.Primes) :
    ∃ y : Flow.line × G, y.1 = 1 ∧ range (finite b S p) =
      range (fun w => y * finite b R p w * y⁻¹) := by
  obtain ⟨y,h,l⟩ := zero_conjugates b R S p
  refine ⟨y,h,?_⟩
  rw [← orbit_finite b R p y,← l]
  simpa using (orbit_finite b S p 1).symm

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
