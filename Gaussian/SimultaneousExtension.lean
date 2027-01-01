import Gaussian.FiniteConstraints

/-! Simultaneous extension over arbitrary (even uncountable)
systems of fields with embeddings. For a nested tower it suffices
to check label preservation and agreement on the overlaps. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z} {w : A ≃ₜ* B}

variable {ι : Type*} {L : ι → Type} [∀ a, Field (L a)]
    {α : ∀ a, L a →+* Qb} (m : ∀ a, fieldGroup D (α a) ≃ₜ* fieldGroup D' (α a))
open Set

theorem simultaneous_iff (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws baseQ) (k' : D'.Laws baseQ) :
    (∃ g, Admissible D D' φ φ' g ∧ ∀ a, InducedBy (m a) g) ↔
    ∀ s : Finset ι, ∃ g, Admissible D D' φ φ' g ∧ ∀ a ∈ s, InducedBy (m a) g := by
  constructor
  · rintro ⟨g,r,p⟩ s
    exact ⟨g,r,fun a _ => p a⟩
  intro p
  obtain ⟨f,r,_⟩ := p ∅
  have : T2Space D'.Z := T.f.toHomeomorph.isEmbedding.t2Space
  let I := Σ a, fieldGroup D (α a)
  let x (i : I) := i.2.val
  let y (i : I) := (m i.1 i.2).val
  have fin (s : Finset I) : ∃ g, Admissible D D' φ φ' g ∧
      ∀ a ∈ s, g (x a) ∈ ({y a} : Set D'.Z) := by
    obtain ⟨g,v,q⟩ := p (s.image Sigma.fst)
    exact ⟨g,v,fun a z => (q _ (Finset.mem_image_of_mem _ z) a.2).symm⟩
  obtain ⟨g,u,q⟩ := (finite_constraints T x (fun a => {y a})
    (fun _ => isClosed_singleton) h t l o b j k k' r).mpr fin
  exact ⟨g,u,fun a z => (show g (x ⟨a,z⟩) = y ⟨a,z⟩ from q ⟨a,z⟩).symm⟩

theorem overlap_needed {g : D.Z ≃ₜ* D'.Z} (u : ∀ a, InducedBy (m a) g)
    (a b : ι) (x : fieldGroup D (α a)) (y : fieldGroup D (α b)) (q : x.val = y.val) :
    (m a x).val = (m b y).val := by rw [u a x,u b y,q]

end WeilDescent

end ReturnComparison.Gaussian
