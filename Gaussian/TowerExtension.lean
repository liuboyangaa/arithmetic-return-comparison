import Gaussian.SimultaneousExtension

/-! An exact criterion when the family of field subgroups is directed
upwards. This includes any chain. Non-nested systems are treated by
the finite criterion in SimultaneousExtension. -/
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

variable {ι : Type*} {L : ι → Type} [∀ a, Field (L a)] [∀ a, NumberField (L a)]
    {α : ∀ a, L a →+* Qb} (m : ∀ a, fieldGroup D (α a) ≃ₜ* fieldGroup D' (α a))

def Consistent (m : ∀ a, fieldGroup D (α a) ≃ₜ* fieldGroup D' (α a)) : Prop :=
  ∀ a b (x : fieldGroup D (α a)) (y : fieldGroup D (α b)),
    x.val = y.val → (m a x).val = (m b y).val

theorem tower_extension [Nonempty ι]
    (dir : Directed (· ≤ ·) (fun a => fieldGroup D (α a)))
    (h : W.IsWeil) (t : ∀ z, W.gal (φ' z) = D'.gal z)
    (l : KilledBelow D' φ') (o : GeneralLinearForms.Unique.Over T.γ)
    (b : Hilbert B) (j : CentralKernel.Separated (Der B))
    (k : D.Laws baseQ) (k' : D'.Laws baseQ)
    (p : ∀ a, D.Laws (α a)) (r : ∀ a, D'.Laws (α a))
    (c : Admissible D D' φ φ' f) :
    (∃ g, Admissible D D' φ φ' g ∧ ∀ a, InducedBy (m a) g) ↔
    Consistent m ∧ ∀ a, ExactOn φ φ' (m a) ∧ FieldLabels T (m a) := by
  constructor
  · rintro ⟨g,q,u⟩
    refine ⟨overlap_needed m u,fun a => ⟨fun x => ?_,?_⟩⟩
    · rw [u _ x,q.2]
    · exact field_labels_of_global T (of_laws (p a)) (of_laws (r a)) q.1 (u a)
  rintro ⟨d,H⟩
  apply (simultaneous_iff T m h t l o b j k k').mpr
  intro s
  have large : ∃ a, ∀ w ∈ s, fieldGroup D (α w) ≤ fieldGroup D (α a) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary _,by simp⟩
    | @insert i z _ ih =>
      obtain ⟨v,g⟩ := ih
      obtain ⟨u,x,y⟩ := dir i v
      refine ⟨u,fun w a => ?_⟩
      rcases Finset.mem_insert.mp a with rfl|a
      · exact x
      · exact (g w a).trans y
  obtain ⟨a,u⟩ := large
  obtain ⟨y,q,v⟩ := (field_orbit T h t l o b j (p a) (r a) c.1 c.2).mp (H a)
  obtain ⟨g,cc,s',w⟩ := lift_inner t c.1 c.2 q
  refine ⟨g,⟨cc,s'⟩,fun z k x => ?_⟩
  let X : fieldGroup D (α a) := ⟨x.val,u z k x.2⟩
  exact (d z a x X rfl).trans ((v X).trans (w x.val).symm)

end WeilDescent

end ReturnComparison.Gaussian
