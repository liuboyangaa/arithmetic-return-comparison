import Gaussian.ClosureFunctor
import GaussianModel.QuaternionForms.LocalFactors.Stabilisers

/-! The same comparison transports every local datum. Alternative
choices for the same largest local extension introduce one conjugator
in the time kernel for the entire local group. -/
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

def pull (e : ∀ t, f (i t) = j t) (h : Transports β δ f q)
    (v : Translations.Embedding δ j T) : Translations.Embedding β i T where
  e := v.e.comp f
  base t := by simp [e,v.base]
  ι := q.toMonoidHom.comp v.ι
  fst s := (h.1 _).trans (v.fst s)
  equivariant s t := (v.equivariant s (f t)).trans (congrArg v.e (h.2 _ t))

omit [CompactSpace G] [CompactSpace H] [IsTopologicalGroup H] in
theorem compare_local (b : β.Extends α i (.fst _ G))
    (e : ∀ t, f (i t) = j t) (h : Transports β δ f q)
    (u : Translations.Embedding β i T) (v : Translations.Embedding δ j T) :
    ∃ g : Flow.line × G, g.1 = 1 ∧ (∀ t, v.e (f t) = u.e (β g t)) ∧
      ∀ s, q (v.ι s) * g = g * u.ι s := by
  obtain ⟨g,t,l⟩ := b.conjugate u.e (pull e h v).e (by
    simp [(pull e h v).base,u.base])
  replace l (x) : v.e (f x) = u.e (β g x) := l x
  refine ⟨g,t,l,fun s => β.eq_of_apply fun y => u.e.injective ?_⟩
  rw [β.mul_apply,β.mul_apply,← l,← h.2,← v.equivariant,l,u.equivariant]

end ClosureComparison
end ReturnComparison.Gaussian
