import Gaussian.ClosureLocal

/-! A single conjugator on every quotient, and direct transport
of arbitrary levels; the Galois closure is not reduced to its
abstract representation semiring. -/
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
  {u : Translations.Embedding β i T} {v : Translations.Embedding δ j T}

variable {Z : Flow} {p : Flow.line × G →ₜ* Z}

def pushLevel (e : ∀ t, f (i t) = j t) (k : Transports β δ f q)
    (m : Translations.Level α β i p) :
    Translations.Level α δ j (p.comp q) where
  X := m.X
  j := f.comp m.j
  base t := by simp [m.base,e]
  equivariant s t := (k.2 s _).trans (congrArg f (m.equivariant _ t))

omit [CompactSpace G] [CompactSpace H] [IsTopologicalGroup H] in
theorem simultaneous_levels (b : β.Extends α i (.fst _ G))
    (e : ∀ t, f (i t) = j t) (h : Transports β δ f q)
    (u : Translations.Embedding β i T) (v : Translations.Embedding δ j T) :
    ∃ g : Flow.line × G, g.1 = 1 ∧
      ∀ {Y : Flow} (r : Flow.line × G →ₜ* Y) (m : Translations.Level α β i r),
        (∀ t, v.e ((pushLevel e h m).j t) = u.e (m.j (m.X.β (r g) t))) ∧
        ∀ s, r (q (v.ι s)) * r g = r g * r (u.ι s) := by
  obtain ⟨g,k,l,w⟩ := compare_local b e h u v
  refine ⟨g,k,fun r m => ⟨fun t => ?_,fun s => ?_⟩⟩
  · exact (l _).trans (congrArg u.e (m.equivariant g t))
  · rw [← map_mul,← map_mul,w]

end ClosureComparison
end ReturnComparison.Gaussian
