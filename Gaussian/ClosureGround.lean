import Gaussian.ClosureLevels
import Gaussian.Base
import GaussianModel.QuaternionForms.LocalFactors.Main
import GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension

/-! Every original Base supplies the ground hypotheses used for
injectivity at ALL primes, via the source Frobenius-system theorem. -/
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

theorem base_ground (B : AbelianMotives.Base) {K : Type} [CField K]
    {α : Translations K Flow.line} {φ : OpsIn K B.L₀} (h : φ.PresentsCover B.Θ.cover α) :
    α.Integral ∧ α.Hypothesis ∧ (∀ p : Nat.Primes, α.HasSpin p) ∧ α.LocalGroupsTheorem univ := by
  have := B.ground.large
  have F := B.ground.mainTheorems
  exact ⟨h.integral,h.hypothesis F,h.hasSpin F,theoremC_of_motives h F⟩

theorem base_closure (B : AbelianMotives.Base) :
    ∃ (K : Type) (_ : CField K) (α : Translations K Flow.line)
      (φ : OpsIn K B.L₀), φ.PresentsCover B.Θ.cover α ∧ α.Integral ∧
        α.Hypothesis ∧ (∀ p : Nat.Primes, α.HasSpin p) ∧ α.LocalGroupsTheorem univ := by
  have := B.ground.large
  obtain ⟨K,k,α,φ,a⟩ := exists_presentsCover B.Θ.cover
  exact ⟨K,k,α,φ,a,base_ground B a⟩

end ClosureComparison
end ReturnComparison.Gaussian
