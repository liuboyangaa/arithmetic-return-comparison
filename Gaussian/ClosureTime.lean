import Gaussian.ClosurePeriods

/-! The image time lattice, hence the label of each orbit, can
be read from the subgroup. -/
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

theorem orbit_time (s : Spot) (g : Flow.line × G) :
    (fun y : Flow.line × G => Flow.line.pos y.1) ''
      (orbit b R s g : Set (Flow.line × G)) = s.periods := by
  rw [orbit_image b R s g,← range_comp]
  refine Eq.trans ?_ ((D.top s).holds (eventually_image _ (D.above s))).1
  apply congrArg Set.range
  funext t
  change Flow.line.pos (g.1 * ((R s).ι t).1 * g.1⁻¹) = _
  rw [(R s).fst,← (D.top s).M.π.pos_map,← Cocompact.pos_coe]
  congr 1
  apply mul_inv_eq_of_eq_mul
  exact (show ∀ a b : Multiplicative ℝ, a * b = b * a from mul_comm) _ _

theorem orbit_infinite (g : Flow.line × G) :
    (orbit b R none g : Set (Flow.line × G)) =
      range (fun t => g * infinite b R t * g⁻¹) :=
  (orbit_image b R none g).trans (D.real.symm.surjective.range_comp
    (fun t => g * mapAt b R none t * g⁻¹)).symm

theorem orbit_finite (p : Nat.Primes) (g : Flow.line × G) :
    (orbit b R p g : Set (Flow.line × G)) =
      range (fun t => g * finite b R p t * g⁻¹) :=
  (orbit_image b R p g).trans ((D.adic p).symm.surjective.range_comp
    (fun t => g * mapAt b R p t * g⁻¹)).symm

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
