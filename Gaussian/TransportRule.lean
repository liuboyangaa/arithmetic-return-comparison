import Gaussian.ConjugateMatrices

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives.BaseExistence₄
variable [Sheaves L] [Places L] {σ : GalQ}

def transport (M : Mx A) (h : SameReadings A B σ) : Mx B where
  ultra := M.ultra
  le_atTop := M.le_atTop
  sites := M.sites
  countable := M.countable
  op a := M.op (pull σ a)
  op_one := by rw [_root_.map_one,M.op_one]
  op_add t k := by rw [map_add,M.op_add (pull_admissible σ t) (pull_admissible σ k)]
  op_mul t k := by rw [map_mul,M.op_mul (pull_admissible σ t) (pull_admissible σ k)]
  op_congr t e := M.op_congr (pull_admissible σ t)
    (e.mono fun D d => congrArg σ.symm.toRingEquiv.toRingHom.mapMatrix d)
  on_op t := M.on_op (pull_admissible σ t)
  mor t := mor_same (M.mor (pull_size σ t))
    (marked_sizes h (relabel_simple _ t.simple) t.simple (fun _ => rfl))
  rk_diagonal s := by
    rw [pull_rational]
    · exact M.rk_diagonal s
    · intro D i j
      by_cases p : i = j
      · by_cases b : i ∈ s D
        · exact ⟨1,by simp [← p,b]⟩
        · exact ⟨0,by simp [← p,b]⟩
      exact ⟨0,by simp [p]⟩

theorem transport_fixes (M : Mx A) (h : SameReadings A B σ)
    {a : Big} (k : rationalEntries a) : (transport M h).op a = M.op a :=
  congrArg M.op (pull_rational σ k)

end ScalarActions
end ReturnComparison.Gaussian
