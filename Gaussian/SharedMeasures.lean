import Gaussian.ClosureWitness
import Gaussian.RankSerre
import GaussianModel.Foundations.CategoriesAndStructures.RanksDegreesSlopes

/-! Translation into the original Gaussian statement language.
The extra condition is stated entirely in that language. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Common
open GaussianFoundations GaussianFoundations.Statement
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]
  [Numbers C] [Rules C] {X Y : C}

def account (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]
    [Numbers C] [Rules C] : Arithmetic.Measures C :=
  Arithmetic.accounting rank degree (fun _ h => Rules.rank_add h) (fun _ h => Rules.degree_add h)
    (by
      intro X n
      rcases (Rules.rank_nonneg X).eq_or_lt with k|k
      · exact Or.inr ⟨k.symm,Rules.length_pos k.symm (mt (IsZero.iff_id_eq_zero X).mp n)⟩
      · exact Or.inl k)

theorem constant (X : C) :
    IsConstant X ↔ Arithmetic.Neutral (account C) X := by
  rw [Bridge.constant_iff]
  constructor
  · rintro ⟨_,d,n⟩
    refine ⟨d,?_⟩
    intro Y i m
    change degree Y ≤ 0
    rw [← Bridge.adds_iso degree (Subobject.underlyingIso i).hom]
    simpa using n (Subobject.mk i)
  · rintro ⟨d,p⟩
    have q (T : Subobject X) : degree (T : C) ≤ 0 := p _ T.arrow
    refine ⟨?_,d,fun T => ?_⟩
    · intro T h
      rw [← T.mk_arrow,Subobject.mk_eq_bot_iff_zero]
      exact IsZero.eq_of_src (by_contra fun n => (Rules.length_pos h n).not_ge (q T)) _ _
    · simpa using q T

def Tail (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] : Prop :=
  ∀ H : C, IsConstant H → rank H = 1 →
    ∃ P : ℕ → C, IsConstant (P 0) ∧ rank (P 0) = 1 ∧
      ∀ j, Nonempty (P j ≅ H ⊗ P (j+1))

theorem of_tail (t : Tail C) : Arithmetic.ConstantTail (account C) := by
  intro H h u
  obtain ⟨P,p,q,k⟩ := t H ((constant _).mpr h) u
  exact ⟨P,(constant _).mp p,q,k⟩

theorem half (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]
    [Numbers C] [Rules C] :
    ∃ X, Arithmetic.Neutral (account C) X ∧ (account C).rank X = 1/2 := by
  obtain ⟨X,p,k⟩ := Rules.exists_constant (C := C) (show 0 ≤ (1:ℝ)/2 by norm_num)
  exact ⟨X,(constant _).mp p,k⟩

end Common
end ReturnComparison.Gaussian
