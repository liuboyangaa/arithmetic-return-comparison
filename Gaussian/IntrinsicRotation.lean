import Gaussian.SpinInner

/-! Intrinsic conjugacy of rotations over the same completion,
even for different top coverings, discs and shapes. -/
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

omit [CompactSpace G] in
theorem local_tower (b : β.Extends α i (.fst _ G))
    (U : Translations.Embedding β i T) (V : Translations.Embedding β i P)
    {j : T.M.L →ᵥ P.M.L} {r : ScaledHom P.M.G T.M.G}
    (k : ∀ y, j (T.M.φ y) = P.M.φ y) (c : P.M.T.Covers T.M.T j r) :
    ∃ g : Flow.line × G, g.1 = 1 ∧
      (∀ t, V.e t = j (U.e (β g t))) ∧
      ∀ s, V.ι s * g = g * U.ι (r s) := by
  obtain ⟨g,l,e⟩ := b.conjugate (j.toOpHom.comp U.e) V.e (by
    intro y
    change V.e (i y) = j (U.e (i y))
    rw [U.base,V.base,k])
  replace e (x) : V.e x = j (U.e (β g x)) := e x
  refine ⟨g,l,e,fun s => β.eq_of_apply fun x => U.e.injective (j.injective ?_)⟩
  change j (U.e (β (V.ι s * g) x)) = j (U.e (β (g * U.ι (r s)) x))
  rw [β.mul_apply,β.mul_apply,← e,← V.equivariant,e,c.apply_map,U.equivariant]

theorem intrinsic_rotation {j : T.M.L →ᵥ P.M.L} {r : ScaledHom P.M.G T.M.G}
    (c : P.M.T.Covers T.M.T j r) :
    ∃ a : S3, ∀ s, T.Y.rot (r s) = a * P.Y.rot s * a⁻¹ := by
  obtain ⟨a,e⟩ := T.obeys.pull_eq_conj P.obeys c.isQuot.nearQuot T.bot
  refine ⟨a,fun s => ?_⟩
  have m : (s,T.Y.rot (r s)) ∈ (T.Y.pull r).graph := T.Y.rot_mem _
  rw [e,Shape.mem_conj,P.Y.mem_graph_of_bot P.bot] at m
  rw [m]
  group

end ClosureComparison
end ReturnComparison.Gaussian
