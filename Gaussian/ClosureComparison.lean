import Gaussian.ClosureEquation

/-! Simultaneous comparison of global groups and all local embeddings.
All diagrams commute on the nose for transported choices. Independent
choices work up to time-zero conjugacy at each place. -/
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

variable [α.Integral] (b : β.Extends α i (.fst _ G)) (d : δ.Extends α j (.fst _ H))

def pullChoices (e : ∀ t, f (i t) = j t) (k : Transports β δ f q) (S : D.Choices δ j) :
    D.Choices β i := fun s => pull e k (S s)

theorem strict (e : ∀ t, f (i t) = j t) (k : Transports β δ f q) (S : D.Choices δ j) :
    (∀ t, q (infinite d S t) = infinite b (pullChoices e k S) t) ∧
      ∀ p t, q (finite d S p t) = finite b (pullChoices e k S) p t :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem independent (e : ∀ t, f (i t) = j t) (k : Transports β δ f q)
    (R : D.Choices β i) (S : D.Choices δ j) :
    ∃ g : Spot → Flow.line × G, (∀ s, (g s).1 = 1) ∧
      (∀ t, q (infinite d S t) * g none = g none * infinite b R t) ∧
      (∀ p t, q (finite d S p t) * g p = g p * finite b R p t) ∧
      ∀ s t, (S s).e (f t) = (R s).e (β (g s) t) := by
  choose g l m h using fun s => compare_local b e k (R s) (S s)
  exact ⟨g,l,fun t => h none (D.real.symm t),
    fun p t => h p ((D.adic p).symm t),m⟩

theorem simultaneous [AlgClosed L] [AlgClosed J] (D : Coordinates α) :
    ∃ (f : L →ₒ J) (q : (Flow.line × H) ≃ₜ* (Flow.line × G))
      (R : D.Choices β i) (S : D.Choices δ j),
      (∀ t, f (i t) = j t) ∧ Transports β δ f q ∧
      α.Decomposes β i (infinite b R) (finite b R) ∧
      α.Decomposes δ j (infinite d S) (finite d S) ∧
      (∀ t, q (infinite d S t) = infinite b R t) ∧
      ∀ p t, q (finite d S p t) = finite b R p t := by
  obtain ⟨u,r,e,k⟩ := comparison b d
  obtain ⟨S⟩ := choices d D
  exact ⟨u,r,pullChoices e k S,S,e,k,decomposes _ _,decomposes _ _,strict b d e k S⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
