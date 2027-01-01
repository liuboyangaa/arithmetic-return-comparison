import Gaussian.LevelSetting

/-! A joint metrizable quotient retaining both candidate Galois
readouts. There is no metrizability assumption on the original
global group, and no presumed relation between the two kernels. -/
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


omit [IsTopologicalGroup G] [CompactSpace G] in
theorem time_trivial (π : Flow.line × G →ₜ* GalQ) (x : Flow.line × G) :
    π (1,x.2) = π x := by
  have m : π (x.1,1) = 1 := by
    exact map_real (π.comp (ContinuousMonoidHom.inl Flow.line G)) (Flow.line.pos x.1)
  rw [← one_mul (π (1,x.2)),← m,← map_mul]
  simp

theorem paired_level (b : β.Extends α i (.fst _ G))
    (π ρ : Flow.line × G →ₜ* GalQ) :
    ∃ (Z : Flow) (r : Flow.line × G →ₜ* Z) (_ : Translations.Level α β i r)
      (χ ψ : Z →ₜ* GalQ), Surjective r ∧ χ.comp r = π ∧ ψ.comp r = ρ := by
  have : TopologicalSpace.MetrizableSpace GalQ := Motives.GalQ.metrizable
  let k : G →ₜ* GalQ × GalQ :=
    (π.prod ρ).comp (ContinuousMonoidHom.inr Flow.line G)
  let A := k.toMonoidHom.range
  have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_range k.continuous)
  have : TopologicalSpace.MetrizableSpace A :=
    TopologicalSpace.MetrizableSpace.subtype (A : Set (GalQ × GalQ))
  let u : G →ₜ* A := ⟨k.toMonoidHom.rangeRestrict,k.continuous.subtype_mk _⟩
  have su : Surjective u := MonoidHom.rangeRestrict_surjective _
  let r : Flow.line × G →ₜ* Flow.prod A := .prodMap (.id _) u
  have sr : Surjective r := surjective_id.prodMap su
  obtain ⟨m,_⟩ := b.exists_fixed r sr fun _ => rfl
  let v : Flow.prod A →ₜ* GalQ × GalQ :=
    (show A →ₜ* GalQ × GalQ from ⟨A.subtype,continuous_subtype_val⟩).comp (Flow.snd A)
  exact ⟨_,r,m,(ContinuousMonoidHom.fst _ _).comp v,(ContinuousMonoidHom.snd _ _).comp v,sr,
    DFunLike.ext _ _ (time_trivial π),DFunLike.ext _ _ (time_trivial ρ)⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
