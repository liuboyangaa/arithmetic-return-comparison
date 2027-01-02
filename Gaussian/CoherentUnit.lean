import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Axioms

noncomputable section
namespace ReturnComparison.Gaussian
namespace Coherent
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]

omit [Sheaves L] in
theorem bit (Q : L.Sub Unit) (o : On ∅ Q) : rk Q = 0 ∨ rk Q = 1 := by
  have h := (On.indep o o (by simp)).rk_inf
  rw [inf_idem] at h
  have e : rk Q * (rk Q - 1) = 0 := by rw [mul_sub,← h,mul_one,sub_self]
  rwa [mul_eq_zero,sub_eq_zero] at e

theorem unit_rank (Y : Subobject (free L .unit)) :
    rank (Y : Obj L) = 0 ∨ rank (Y : Obj L) = 1 := by
  rw [rank_sub,show (free L .unit).bot = ⊥ from rfl,Number.size_bot,sub_zero,
    size_unit,rank_of_eq_rk_sat]
  have k := Fam.lies (sub Y) (grade 0)
  have z : sites (grade 0).1 = ∅ := by
    rw [Multiset.card_eq_zero.mp (card_grade 0)]
    simp [sites]
  rw [z] at k
  let e := Equiv.ofUnique (Shape.unit.Fib (grade 0)) Unit
  have o := Lies.on_sat k
  have u := bit ((sat ((sub Y).fib (grade 0))).reindex e) (Class.reindex _ o)
  rwa [rk_reindex] at u

theorem tensor_rank (Y : Subobject (𝟙_ (Obj L))) :
    rank (Y : Obj L) = 0 ∨ rank (Y : Obj L) = 1 := unit_rank Y

end Coherent
end ReturnComparison.Gaussian
