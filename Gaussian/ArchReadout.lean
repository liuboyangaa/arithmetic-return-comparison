import Gaussian.RealGenerators
import Gaussian.InfinitePoints

/-! The archimedean Galois readout is forced by the finite ones.
In particular j has nontrivial projection. -/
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

open ReturnComparison.Gaussian.Realization
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)
    {π : Flow.line × G →ₜ* GalQ}

theorem arch_witness (a : ∀ p, Reads π (finite b R p)) :
    ∃ (x : WeilReal) (v : AlgebraicPrime), ComplexAt v (π (infinite b R x)) := by
  obtain ⟨Z,r,m,χ,_,_,e,_⟩ := paired_level b π π
  subst π
  obtain ⟨κ,A⟩ := Integral.out m.X
  obtain ⟨S,⟨U,o,y⟩,z⟩ := A.crossing
  have data : Setting U κ S χ :=
    ⟨o,y,z,tests_large (fun p => level_tests b R m p (a p)) A⟩
  let l := (D.top none).localisation m.X
  obtain ⟨v,⟨c,h,u⟩,_⟩ := infinity_place A data (l.above.isOver.mpr (D.above none))
  obtain ⟨w,i,_,k⟩ := (u 0 c).mpr (Or.inr rfl)
  obtain ⟨t,f⟩ := l.surjective ⟨w,i⟩
  have k' : χ (l.r t) = c := (congrArg (fun x : l.o.D => χ x) f).trans k
  obtain ⟨g,_,j⟩ := (R none).level m l
  refine ⟨D.real t,χ g • v,?_⟩
  change ComplexAt _ (χ (r ((R none).ι (D.real.symm (D.real t)))))
  rw [D.real.symm_apply_apply,j,map_mul,map_mul,map_inv,k']
  exact h.moves _

theorem arch_trivial (π : Flow.line × G →ₜ* GalQ) (u : ℂˣ) :
    π (infinite b R (complexLine u)) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous
    (fun t : ℂˣ => π (infinite b R (complexLine t)))
    (π.continuous.comp ((infinite b R).continuous.comp complex_cont)) u 1

theorem arch_conj (a : ∀ p, Reads π (finite b R p)) :
    ∃ e : Qbar →+* ℂ, ∀ t, e (π (infinite b R jReal) t) = star (e t) := by
  obtain ⟨w,v,h⟩ := arch_witness b R a
  obtain ⟨z,rfl|rfl⟩ := real_cases w
  · exact (h.nontrivial (arch_trivial b R π z)).elim
  rw [map_mul,map_mul,arch_trivial,mul_one] at h
  obtain ⟨_,e,_,f⟩ := h
  exact ⟨e,f⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
