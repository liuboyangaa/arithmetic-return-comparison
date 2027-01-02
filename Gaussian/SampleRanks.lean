import Gaussian.SampleSizes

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

theorem top_filter (M : Mx A) : (↑(M.ultra.map r.read) : Filter ℕ) ≤ atTop :=
  r.large.mono_left M.le_atTop

theorem rank (M : Mx A) (s : ∀ D : ℕ, Finset (Fin (D^2))) :
    Tendsto (fun D => ((s D).card : ℝ) / (D : ℝ)^2) (M.ultra.map r.read)
      (𝓝 (rk (M.op (r.sample (fun D => projector Qbar (s D)))).range)) := by
  let t := fun D => (s (r.read D)).map (inc (Nat.pow_le_pow_left (r.le D) 2))
  have h := (M.rk_diagonal t).div (r.ratio.mono_left M.le_atTop) one_ne_zero
  rw [div_one] at h
  rw [sample_projector,Ultrafilter.coe_map,tendsto_map'_iff]
  apply h.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono M.le_atTop] with D p
  simp only [Function.comp_apply,t,Finset.card_map,Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity : (D : ℝ)^2 ≠ 0)]

theorem full_rank (M : Mx A) : rk (M.op (r.sample 1)).range = 1 := by
  have h := r.rank M (fun _ => Finset.univ)
  simp only [full,Finset.card_univ,Fintype.card_fin,Nat.cast_pow] at h
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono (r.top_filter M)] with D p
  exact (div_self (by positivity : (D : ℝ)^2 ≠ 0)).symm

theorem sample_one (M : Mx A) : M.op (r.sample 1) = 1 := by
  have a : (r.sample 1).Admissible := by
    have e : diag 1 = 1 := by funext D; simp [diag]
    exact r.adm (e ▸ admissible ringSeq.one_mem)
  have e : M.op (r.sample 1) * M.op (r.sample 1) = M.op (r.sample 1) := by
    rw [← M.op_mul a a,← r.sample_mul,one_mul]
  have j : Function.Surjective (M.op (r.sample 1)) :=
    by rw [Lin.Map.surjective_iff,← rk_eq_card,r.full_rank]; simp
  apply Lin.Map.ext
  intro x
  obtain ⟨y,rfl⟩ := j x
  exact congrArg (fun f : L.Map Unit Unit => f y) e

end Window
end ScalarActions
end ReturnComparison.Gaussian
