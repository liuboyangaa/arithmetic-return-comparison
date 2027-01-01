import Gaussian.LevelTests
import Gaussian.Projection

/-! Tests on local coordinate maps imply the original cofinite
crossing condition on the whole metrizable quotient. -/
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


variable {X : α.Extension Z} {κ : Measure Z}

theorem tests_at_quotient (h : ∀ p, Tests X χ p)
    (N : Subgroup GalQ) [N.Normal] (o : IsOpen (N : Set GalQ)) :
    X.Frobenius ((QuotientGroup.mk' N).comp χ.toMonoidHom)
      (fun p g => ∃ σ, IsFrobenius p σ ∧ ↑σ = g) := by
  filter_upwards [eventually_inertia_subset (o.mem_nhds (one_mem N))] with p m hp
  obtain ⟨u,a,k,z,f,w,j⟩ := h ⟨p,hp⟩
  refine ⟨u,a,fun x v e => ?_,z,f,w,χ z,j,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mpr (m hp (k x v e))

theorem tests_large (h : ∀ p, Tests X χ p) (A : Cone.Arithmetic X.β κ)
    (U : Subgroup GalQ) (o : IsOpen (U : Set GalQ)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → TrueAt κ χ U p := by
  let N := U.normalCore
  have op : IsOpen (N : Set GalQ) := ShtukaTheory.Galois.isOpen_normalCore o
  have := QuotientGroup.discreteTopology op
  filter_upwards [(tests_at_quotient h N op).ae A] with p y hp j n
  obtain ⟨z,⟨σ,t,e⟩,k⟩ := y hp
  let V := {x : GalQ ⧸ N | ∃ τ, IsFrobenius p τ ∧ ↑(τ ^ j) = x}
  have q : MeasurableSet ((QuotientGroup.mk' N ∘ χ) ⁻¹' V) :=
    ((isOpen_discrete V).preimage ((QuotientGroup.continuous_mk (N := N)).comp χ.continuous)).measurableSet
  refine (k j n _ q ?_).mono fun _ ⟨τ,b,l⟩ => ⟨τ,b,U.normalCore_le (QuotientGroup.eq.mp l)⟩
  intro g x m
  refine ⟨_,t.conj (χ g),?_⟩
  change (↑(χ x) : GalQ ⧸ N) = _ at m
  change (↑_ : GalQ ⧸ N) = ↑(χ (g*x*g⁻¹))
  rw [← e] at m
  simp [m]

theorem common_level [α.Integral] (X : α.Extension Z) {χ' : Z →ₜ* GalQ}
    (h : ∀ p, Tests X χ p) (k : ∀ p, Tests X χ' p) :
    ∃! a : GalQ, ∀ z, χ' z * a = a * χ z := by
  obtain ⟨_,A⟩ := Integral.out X
  obtain ⟨_,⟨_,b,c⟩,d⟩ := A.crossing
  exact conjugator_of_large ⟨b,c,d,tests_large h A⟩ (tests_large k A)

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
