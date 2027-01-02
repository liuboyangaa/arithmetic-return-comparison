import GaussianModel.Foundations.Classes.LinearRelations
import Gaussian.GradeRank

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}

omit [Sheaves L] in
theorem discrete (ι : Type) [Finite ι] (X : L.Sub ι) (h : On ∅ X) :
    ∃ n : ℕ, rk X = n := by
  revert X
  refine Bridge.sum_induction (P := fun ι _ => ∀ X : L.Sub ι, On ∅ X → ∃ n : ℕ, rk X = n)
    ?_ ?_ ?_ ι
  · intro ι κ _ _ e ih Y p
    obtain ⟨n,d⟩ := ih (Y.reindex e.symm) (Class.reindex _ p)
    rw [rk_reindex] at d
    exact ⟨n,d⟩
  · intro Y _
    have u := rk_le_card Y
    simp at u
    exact ⟨0,by simpa using le_antisymm u (rk_nonneg Y)⟩
  · intro ι _ ih Y p
    obtain ⟨n,d⟩ := ih (Y.map .fst) (Class.map _ p)
    have q := Coherent.bit (Y.comap .inr) (Class.comap _ p)
    rw [← rk_map_fst_add Y,d]
    rcases q with e|e
    · exact ⟨n,by rw [e,add_zero]⟩
    · exact ⟨n+1,by rw [e,Nat.cast_add,Nat.cast_one]⟩

theorem constant_integer (X : Fam L s) :
    ∃ n : ℕ, sizeAt (grade 0) X = n := by
  have k := X.lies (grade 0)
  have z : sites (grade 0).1 = ∅ := by
    rw [Multiset.card_eq_zero.mp (card_grade 0)]
    simp [sites]
  rw [z] at k
  exact discrete _ _ (Lies.on_sat k)

end Profile
end ReturnComparison.Gaussian
