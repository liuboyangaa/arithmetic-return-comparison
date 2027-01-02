import Gaussian.SampleRanks

/-! Exact change of dimension on the same world, preserving the marking. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars Topology Corner
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

namespace Window
variable (r : Window)

def rule (M : Mx A) : Mx A where
  ultra := M.ultra.map r.read
  le_atTop := r.top_filter M
  sites := M.sites
  countable := M.countable
  op a := M.op (r.sample a)
  op_one := r.sample_one M
  op_add h k := by rw [r.sample_add,M.op_add (r.adm h) (r.adm k)]
  op_mul h k := by rw [r.sample_mul,M.op_mul (r.adm h) (r.adm k)]
  op_congr h g := M.op_congr (r.adm h)
    ((r.large.eventually g).mono fun D e => congrArg (pad (D ^ 2)) e)
  on_op h := M.on_op (r.adm h)
  mor h := M.mor (r.size h)
  rk_diagonal s := r.rank M s

theorem op_diag (M : Mx A) (a : ℕ → Qbar) (h : (diag (a ∘ r.read)).Admissible) :
    (r.rule M).op (diag a) = M.op (diag (a ∘ r.read)) := by
  have b : (1 : Big).Admissible := by
    have e : diag 1 = 1 := by funext D; simp [diag]
    exact e ▸ admissible ringSeq.one_mem
  have d : r.sample (diag a) = diag (a ∘ r.read) * r.sample 1 := by
    funext D
    rw [Pi.mul_apply]
    simp only [sample,diag,Function.comp_apply,Pi.one_apply,pad_scalar,
      Matrix.smul_mul,one_mul]
  change M.op (r.sample (diag a)) = _
  rw [d,M.op_mul h (r.adm b),r.sample_one,mul_one]

end Window
end ScalarActions
end ReturnComparison.Gaussian
