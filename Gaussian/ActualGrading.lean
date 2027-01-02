import Gaussian.QuotientTwists
import Gaussian.RankThreshold
import Gaussian.IdealTest

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits
theorem mass_additive (T : Grade) : Arithmetic.Additive (mass (L := L) T) := by
  intro S h
  have := h.mono_f
  have := h.epi_g
  have a := exact_arrow T S.f
  have b := exact_arrow T S.g
  simp only [mass,range_eq_ker h,ker_of_mono,range_of_epi] at a b ⊢
  linarith

theorem mass_card (T : Grade) (E : Obj L) : mass (grade T.card) E = mass T E := by
  unfold mass sizeAt
  rw [rnk.of_grade E.top T,rnk.of_grade E.bot T]

theorem zero_iff (E : Obj L) : rank E = 0 ↔ ∀ n : ℕ, mass (grade n) E = 0 := by
  constructor
  · intro h n
    rw [rank_def,sub_eq_zero] at h
    exact le_antisymm (sub_nonpos.mpr
      (rnk.le_of_size_le (X := E.bot) (Y := E.top) (fun T => monotone (T := T) E.le)
        h.le _)) (nonneg _ _)
  · intro h
    exact rank_vanish (fun T _ => (mass_card T E).symm.trans (h T.card))

theorem mass_integer (E : Obj L) : ∃ n : ℕ, mass (grade 0) E = n := by
  obtain ⟨a,x⟩ := constant_integer E.top
  obtain ⟨b,y⟩ := constant_integer E.bot
  have h := nonneg (grade 0) E
  unfold mass at h ⊢
  rw [x,y] at h ⊢
  have p : b ≤ a := by exact_mod_cast sub_nonneg.mp h
  exact ⟨a-b,(Nat.cast_sub p).symm⟩

def grading (L : Lin) [World L] [Sheaves L] : Grading.Data (Obj L) where
  total := rank
  term n := mass (grade n)
  additive _ h := Rules.rank_add h
  coefficients _ := mass_additive _
  nonneg := Rules.rank_nonneg
  detects := zero_iff
  integral := mass_integer
  bound := mass_le_rank
  product := tensor_lower
  vanishing X Y n h := by
    apply tensor_zero
    intro d
    rw [← mass_card d.1 X,← mass_card d.2 Y]
    exact h _ _ ((split_card d).trans (card_grade n))

end Profile
end ReturnComparison.Gaussian
