import Gaussian.ActualGrading
import Gaussian.CanonicalFiber

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}
open CategoryTheory.Limits
theorem no_grade (h : E.shape.bound ≤ T.card) : mass T E = 0 := by
  simp [mass,sizeAt,Fam.fib_eq_bot _ h]

theorem total_rank (E : Obj L) : rank E = total (fun T => mass T E) := by
  rw [rank_def,rnk.size_eq _ le_rfl,rnk.size_eq _ le_rfl,← Finset.sum_sub_distrib,
    total_eq (N := E.shape.bound) (fun _ l => no_grade l)]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub ..).symm

theorem convolution (T : Grade) (E F : Obj L) :
    mass T (E ⊗ F) =
      ∑ d : Split T, mass (grade d.1.card) E * mass (grade d.2.card) F := by
  simp only [mass_card]
  change rk (sat ((E.top.prod F.top).fib T)) - rk (sat ((E.tensor F).bot.fib T)) = _
  rw [fib_tensor,Fam.fib_prod,Lax.map_reindex,Lax.map_reindex,rk_reindex,rk_reindex,
    Lax.map_sigma,Lax.map_sigma,rk_sigma,rk_sigma,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact rk_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d)
    (Fam.lies_compl _ d) (Fam.le_iff.mp E.le _) (Fam.le_iff.mp F.le _)

/-- Exact multiplication even for two non-bundles. -/
theorem multiply (E F : Obj L) : rank (E ⊗ F) = rank E * rank F := by
  rw [total_rank,total_rank E,total_rank F]
  simp only [convolution]
  rw [total_split (M := E.shape.bound) (N := F.shape.bound)
    (fun i j => mass (grade i) E * mass (grade j) F),
    total_eq (N := E.shape.bound) (fun _ l => no_grade l),
    total_eq (N := F.shape.bound) (fun _ l => no_grade l),Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [NNReal.smul_def,NNReal.coe_mul,smul_eq_mul]
    ring
  · rintro i j (l|l)
    · rw [no_grade (l.trans (card_grade _).ge),zero_mul]
    · rw [no_grade (E := F) (l.trans (card_grade _).ge),mul_zero]

instance monoidal (L : Lin) [World L] [Sheaves L] :
    (Grading.torsion (grading L)).isoModSerre.IsMonoidal :=
  Grading.monoidal (grading L) multiply Rules.right_exact

abbrev Generic (L : Lin) [World L] [Sheaves L] := Serre.Fiber (Grading.torsion (grading L))

end Profile
end ReturnComparison.Gaussian
