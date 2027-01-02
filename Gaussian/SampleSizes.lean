import Gaussian.SampleWindow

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

theorem size {a : Big} {l} (h : a.SizeLe l) : (r.sample a).SizeLe l := by
  obtain ⟨K,j,k⟩ := h.field
  obtain ⟨S,t⟩ := h.integral
  refine ⟨h.simple,⟨K,j,?_⟩,⟨S,?_⟩,fun v ε e => ?_⟩
  · filter_upwards [r.large.eventually k] with D p
    intro i w
    rcases either_entry (a (r.read D)) i w with b|⟨u,y,b⟩
    · rw [sample,b]
      exact zero_mem K
    · rw [sample,b]
      exact p u y
  · filter_upwards [r.large.eventually t] with D p
    intro v f i w
    rcases either_entry (a (r.read D)) i w with b|⟨u,y,b⟩
    · simp [sample,b]
    · simpa only [sample,b] using p v f u y
  · filter_upwards [r.scale (l v) e,r.large.eventually (h.le v _ (half_pos e))] with D l' p
    intro i w
    rcases either_entry (a (r.read D)) i w with b|⟨u,y,b⟩
    · simp [sample,b,(Real.exp_pos _).le]
    · simpa only [sample,b] using (p u y).trans (Real.exp_le_exp.mpr l')

theorem adm {a : Big} (h : a.Admissible) : (r.sample a).Admissible :=
  h.imp fun _ p => r.size p

theorem sample_projector (s : ∀ D : ℕ, Finset (Fin (D^2))) :
    r.sample (fun D => projector Qbar (s D)) = fun D =>
      projector Qbar ((s (r.read D)).map (inc (Nat.pow_le_pow_left (r.le D) 2))) := by
  funext D
  exact pad_projector ..

end Window
end ScalarActions
end ReturnComparison.Gaussian
