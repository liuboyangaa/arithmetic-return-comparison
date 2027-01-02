import Gaussian.StrictWitness

noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]


structure Action (D : Measures C) : Prop where
  ranks : Additive D.rank
  degrees : Additive D.degree
  mono (Q : C) : Neutral D Q → D.rank Q = 1 → (tensorLeft Q).PreservesMonomorphisms
  fixed (Q : C) : Neutral D Q → D.rank Q = 1 → ∀ Z : C,
    D.rank (Q ⊗ Z) = D.rank Z ∧ D.degree (Q ⊗ Z) = D.degree Z

variable {D : Measures C}

omit [MonoidalCategory C] in
theorem strict_numbers (D : Measures C) (r : Additive D.rank) (d : Additive D.degree)
    {X Y : C} (s : Strict X Y) : ¬ (D.rank X = D.rank Y ∧ D.degree X = D.degree Y) := by
  obtain ⟨f,i,p⟩ := s
  rintro ⟨u,v⟩
  have k : D.rank (cokernel f) = 0 := by linarith [Serre.mono_value f r]
  have l : D.degree (cokernel f) = 0 := by linarith [Serre.mono_value f d]
  have n : 𝟙 (cokernel f) ≠ 0 := fun t => p (Abelian.epi_of_cokernel_π_eq_zero f
    (((IsZero.iff_id_eq_zero _).mpr t).eq_of_tgt _ _))
  rcases D.positive _ n with h|h
  · exact h.ne' k
  · exact h.2.ne' l

theorem amplify (a : Action D) {Q : C} (u : Neutral D Q) (k : D.rank Q = 1) :
    Amplifies Q := by
  intro X Y h
  have v := strict_numbers D a.ranks a.degrees h
  obtain ⟨f,m,_⟩ := h
  have := a.mono _ u k
  have j : Mono (Q ◁ f) := (tensorLeft Q).map_mono f
  refine ⟨Q ◁ f,j,?_⟩
  intro e
  have : IsIso (Q ◁ f) := isIso_of_mono_of_epi _
  have t := Arithmetic.value_iso a.ranks (asIso (Q ◁ f))
  have s := D.iso (asIso (Q ◁ f))
  exact v ⟨(a.fixed Q u k X).1.symm.trans (t.trans (a.fixed Q u k Y).1),
    (a.fixed Q u k X).2.symm.trans (s.trans (a.fixed Q u k Y).2)⟩

theorem witness (b : Action D) (t : ConstantTail D)
    (a : ∃ X, Neutral D X ∧ D.rank X = 1/2) : Witness C := by
  obtain ⟨X,h,x⟩ := a
  have m : D.rank (X ⊞ X) = 1 := by rw [(D.sum X X).1,x];norm_num
  obtain ⟨P,p,r,k⟩ := t _ (neutral_sum D h h) m
  obtain ⟨Q,q,s,l⟩ := t _ p r
  exact ⟨⟨X,P,Q,fun j => Classical.choice (k j),fun j => Classical.choice (l j),
    fun e => one_ne_zero (s.symm.trans (D.empty _ e))⟩,amplify b q s⟩

end Arithmetic
end ReturnComparison.Gaussian
