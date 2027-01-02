import Gaussian.CornerDiagonal
import Gaussian.IntegerModels

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars Topology Corner
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

structure Window where
  read : ℕ → ℕ
  le (D) : read D ≤ D
  large : Tendsto read atTop atTop
  ratio : Tendsto (fun D => (read D : ℝ) ^ 2 / (D : ℝ)^2) atTop (𝓝 1)

namespace Window

variable (r : Window)

def sample (a : Big) : Big := fun D => pad (D ^ 2) (a (r.read D))

theorem sample_mul (a b : Big) : r.sample (a*b) = r.sample a * r.sample b := by
  funext D
  exact pad_mul (Nat.pow_le_pow_left (r.le D) 2) _ _

theorem sample_add (a b : Big) : r.sample (a+b) = r.sample a + r.sample b := by
  funext D
  exact pad_add _ _ _

theorem scale (c : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ D : ℕ in atTop,
      (r.read D : ℝ)^2 * (c + ε/2) ≤ (D : ℝ)^2 * (c + ε) := by
  have h := (r.ratio.mul_const (c+ε/2)).eventually
    (gt_mem_nhds (show (1 : ℝ) * (c+ε/2) < c+ε by linarith))
  filter_upwards [h,eventually_gt_atTop 0] with D k d
  rw [mul_comm ((D : ℝ)^2)]
  change (r.read D : ℝ)^2 / (D : ℝ)^2 * (c+ε/2) < c+ε at k
  rw [div_mul_eq_mul_div] at k
  exact ((div_lt_iff₀ (by positivity : 0 < (D : ℝ)^2)).mp k).le

end Window
end ScalarActions
end ReturnComparison.Gaussian
