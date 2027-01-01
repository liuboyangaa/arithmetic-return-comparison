import Gaussian.ClosureIso

/-! Arbitrary closed extensions over the same ground and their
comparisons. The induced outer map is canonical. -/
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

theorem comparison [AlgClosed L] [AlgClosed J] (b : β.Extends α i (.fst _ G))
    (d : δ.Extends α j (.fst _ H)) :
    ∃ (f : L →ₒ J) (q : (Flow.line × H) ≃ₜ* (Flow.line × G)),
      (∀ t, f (i t) = j t) ∧ Transports β δ f q := by
  obtain ⟨u,t⟩ := lift_field b j
  obtain ⟨v,h,_⟩ := unique_transport b d t
  exact ⟨u,v,t,h⟩

omit [CompactSpace G] [CompactSpace H] [IsTopologicalGroup H] in
theorem canonical_outer (b : β.Extends α i (.fst _ G))
    {f' : L →ₒ J} {q' : (Flow.line × H) ≃ₜ* (Flow.line × G)}
    (e : ∀ t, f (i t) = j t) (e' : ∀ t, f' (i t) = j t)
    (k : Transports β δ f q) (k' : Transports β δ f' q') :
    ∃ g : Flow.line × G, g.1 = 1 ∧ (∀ t, f' t = f (β g t)) ∧
      ∀ s, q' s * g = g * q s := by
  obtain ⟨g,t,l⟩ := b.conjugate f f' (by simp [e,e'])
  refine ⟨g,t,l,fun s => β.eq_of_apply fun u => f.injective ?_⟩
  rw [β.mul_apply,β.mul_apply,← l,← k'.2,l,← k.2]

omit [CompactSpace G] [CompactSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem trans {E D : Type} [CField E] [Group D] [TopologicalSpace D]
    {ε : Translations E (Flow.line × D)} {u : J →ₒ E}
    {r : (Flow.line × D) ≃ₜ* (Flow.line × H)}
    (k : Transports β δ f q) (l : Transports δ ε u r) :
    Transports β ε (u.comp f) (r.trans q) :=
  ⟨fun s => (k.1 _).trans (l.1 s),fun s t => (l.2 s _).trans (congrArg u (k.2 _ t))⟩

end ClosureComparison
end ReturnComparison.Gaussian
