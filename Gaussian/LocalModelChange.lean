import Gaussian.IntrinsicRotation

/-! A change of maximal local model induces a topological isomorphism
that identifies the entire local map and the rotation invariant. -/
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
  {o : α.Place} {C : o.Completion} {T : Largest C}
  {P : Largest C}
open GaussianFoundations.Lie QuaternionForms.Spin

theorem scaled_iso {P Q : Type} [Group P] [TopologicalSpace P] [MeasurableSpace P]
    [Scaled P] [Group Q] [TopologicalSpace Q] [MeasurableSpace Q] [Scaled Q]
    (r : ScaledHom P Q) (h : Bijective r) :
    ∃ d : P ≃ₜ* Q, ∀ t, d t = r t := by
  let m := MulEquiv.ofBijective r h
  have i : IsClosedEmbedding r :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨r.continuous,h.1,r.isProperMap.isClosedMap⟩
  have l : Continuous m.symm := by
    apply i.continuous_iff.mpr
    change Continuous (m ∘ m.symm)
    rw [m.self_comp_symm]
    exact continuous_id
  exact ⟨⟨m,r.continuous,l⟩,fun _ => rfl⟩

omit [CompactSpace G] in
theorem model_change (b : β.Extends α i (.fst _ G))
    (U : Translations.Embedding β i T) (V : Translations.Embedding β i P)
    (inj : Injective V.ι) :
    ∃ (d : P.M.G ≃ₜ* T.M.G) (g : Flow.line × G) (a : S3),
      g.1 = 1 ∧ ∀ s, V.ι s * g = g * U.ι (d s) ∧
        T.Y.rot (d s) = a * P.Y.rot s * a⁻¹ ∧ QuaternionForms.pos (d s) = QuaternionForms.pos s := by
  obtain ⟨j,r,l,c,_⟩ := Scaling.Covering.exists_tower (P.top T.M)
  obtain ⟨g,t,_,m⟩ := local_tower b U V l c
  obtain ⟨a,k⟩ := intrinsic_rotation (T := T) (P := P) c
  have y : Injective r := by
    intro x z e
    apply inj
    apply mul_right_cancel (b := g)
    rw [m,m,e]
  obtain ⟨d,u⟩ := scaled_iso r ⟨y,c.surjective⟩
  exact ⟨d,g,a,t,fun s => by rw [u];exact ⟨m s,k s,r.pos_map s⟩⟩

end ClosureComparison
end ReturnComparison.Gaussian
