import Gaussian.ClosureStabilisers

/-! The local monomorphisms are proper and closed embeddings, for
the actual topology of the global group, even for nonmetrizable G. -/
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

theorem time_at (s : Spot) (t : (D.top s).M.G) :
    Flow.line.pos (mapAt b R s t).1 = QuaternionForms.pos t := by
  change Flow.line.pos ((R s).ι t).1 = _
  rw [(R s).fst,← (D.top s).M.π.pos_map,← Cocompact.pos_coe]
  rfl

theorem proper_at (s : Spot) : IsProperMap (mapAt b R s) := by
  have : T2Space (Flow.line × G) := (observation β (.id L)).isEmbedding.t2Space
  have t : Continuous (fun y : Flow.line × G => Flow.line.pos y.1) :=
    Flow.line.continuous_pos.comp continuous_fst
  refine isProperMap_of_comp_of_t2 (mapAt b R s).continuous t ?_
  change IsProperMap fun x => Flow.line.pos (mapAt b R s x).1
  simp only [time_at]
  exact QuaternionForms.isProperMap_pos

theorem closed_images [AlgClosed L] (h : α.Hypothesis) (spin : ∀ p : Nat.Primes, α.HasSpin p) :
    IsClosedEmbedding (infinite b R) ∧ ∀ p, IsClosedEmbedding (finite b R p) := by
  obtain ⟨m,n⟩ := faithful b R h spin
  refine ⟨IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(infinite b R).continuous,m,?_⟩,fun p =>
      IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
        ⟨(finite b R p).continuous,n p,?_⟩⟩
  · exact ((proper_at b R none).comp D.real.symm.toHomeomorph.isProperMap).isClosedMap
  · exact ((proper_at b R p).comp (D.adic p).symm.toHomeomorph.isProperMap).isClosedMap

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
