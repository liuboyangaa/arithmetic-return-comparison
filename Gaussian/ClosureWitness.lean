import Gaussian.TwoTowers

/-! The source uses only an object of rank one half and the
constant-sequence case of relative closure, twice. There is no
hypothesis comparing any two categories. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Arithmetic
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]

def accounting (r d : C → ℝ) (h : Additive r) (k : Additive d)
    (p : ∀ X, 𝟙 X ≠ 0 → 0 < r X ∨ (r X = 0 ∧ 0 < d X)) : Measures C where
  rank := r
  degree := d
  empty := vacuous h
  positive := p
  iso := value_iso k
  sum X Y := ⟨plus h X Y,plus k X Y⟩
  exact := pieces k

def ConstantTail (D : Measures C) : Prop :=
  ∀ H, Neutral D H → D.rank H = 1 →
    ∃ P : ℕ → C, Neutral D (P 0) ∧ D.rank (P 0) = 1 ∧
      ∀ j, Nonempty (P j ≅ H ⊗ P (j+1))

structure Shift (D : Measures C) where
  J : C
  i : J ⟶ 𝟙_ C
  mono : Mono i
  rank : D.rank J = 1
  negative : D.degree J < 0
  exact (X : C) : Neutral D X → Mono (i ▷ X)
  degree (X : C) : Neutral D X →
    D.degree (J ⊗ X) = D.rank J * D.degree X + D.rank X * D.degree J

theorem source_at_one {D : Measures C} (V : Shift D) (t : ConstantTail D)
    (a : ∃ X, Neutral D X ∧ D.rank X = 1/2) :
    ∃ a : Towers C, Neutral D (a.Q 0) ∧ D.rank (a.Q 0) = 1 := by
  obtain ⟨X,h,x⟩ := a
  have m : D.rank (X ⊞ X) = 1 := by rw [(D.sum X X).1,x];norm_num
  obtain ⟨P,p,b,k⟩ := t _ (neutral_sum D h h) m
  obtain ⟨Q,q,c,l⟩ := t _ p b
  have := V.mono
  have n : V.i ≠ 0 := by
    intro z
    have e : 𝟙 V.J = 0 := (cancel_mono V.i).mp (by rw [Category.id_comp,zero_comp,z])
    exact one_ne_zero (V.rank.symm.trans (D.empty _ e))
  have := V.exact _ q
  let f := (V.i ▷ Q 0) ≫ (λ_ (Q 0)).hom
  refine ⟨⟨X,P,Q,fun j => Classical.choice (k j),fun j => Classical.choice (l j),
    V.J,V.i,V.mono,n,f,inferInstance,?_⟩,q,c⟩
  intro g
  have : IsIso f := isIso_of_mono_of_epi _
  have u := D.iso (asIso f)
  rw [V.degree _ q,V.rank,c,one_mul,one_mul] at u
  exact V.negative.ne (add_left_cancel (u.trans (add_zero _).symm))

theorem source {D : Measures C} (V : Shift D) (t : ConstantTail D)
    (a : ∃ X, Neutral D X ∧ D.rank X = 1/2) : Nonempty (Towers C) :=
  (source_at_one V t a).nonempty

end Arithmetic
end ReturnComparison.Gaussian
