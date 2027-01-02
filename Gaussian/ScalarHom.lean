import Gaussian.ScalarSizes
import Gaussian.ScalarSpectra

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

theorem diag_add (a b : ℕ → Qbar) : diag (a + b) = diag a + diag b := by
  funext D
  simp [diag,add_smul]

theorem diag_mul (a b : ℕ → Qbar) : diag (a * b) = diag a * diag b := by
  funext D
  simp [diag,smul_smul,mul_comm]

def rep (M : Mx A) : ringSeq →+* bounded L where
  toFun u := ⟨M.op (diag u.val),by
    obtain ⟨l,e⟩ := admissible u.property
    exact ⟨_,M.mor e⟩⟩
  map_one' := by
    apply Subtype.ext
    change M.op (diag 1) = 1
    rw [show diag 1 = 1 by funext D;simp [diag],M.op_one]
  map_zero' := by
    apply Subtype.ext
    change M.op (diag 0) = 0
    have t := admissible ringSeq.zero_mem
    have h := M.op_add t t
    rw [← diag_add,add_zero] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_mul' u v := by
    apply Subtype.ext
    exact (congrArg M.op (diag_mul u.val v.val)).trans
      (M.op_mul (admissible u.property) (admissible v.property))
  map_add' u v := by
    apply Subtype.ext
    exact (congrArg M.op (diag_add u.val v.val)).trans
      (M.op_add (admissible u.property) (admissible v.property))

end ScalarActions
end ReturnComparison.Gaussian
