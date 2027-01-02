import Gaussian.SampleRule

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

def adjacent (k : ℕ → ℕ) (u : ∀ n, k n ≤ n) (l : ∀ n, n ≤ k n + 1) : Window where
  read := k
  le := u
  large := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (b+1)] with n h
    have := l n
    omega
  ratio := by
    have z : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have p : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 1) := by
      have a : Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using z.const_sub 1
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds
      · filter_upwards [eventually_gt_atTop 0] with n i
        have t : (n : ℝ) ≤ k n + (1 : ℝ) := by exact_mod_cast l n
        have m : (0 : ℝ) < n := by positivity
        rw [le_div_iff₀ m,sub_mul,one_mul,inv_mul_cancel₀ m.ne']
        linarith
      · filter_upwards [eventually_gt_atTop 0] with n i
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n),one_mul]
        exact_mod_cast u n
    simpa only [div_pow,one_pow] using p.pow 2

def even : Window := adjacent (fun n => n - n % 2) (fun _ => Nat.sub_le ..)
  (fun n => by omega)

def odd : Window := adjacent (fun n => n - (n+1) % 2) (fun _ => Nat.sub_le ..)
  (fun n => by omega)

theorem even_mod (D : ℕ) : even.read D % 2 = 0 := by
  change (D - D%2)%2 = 0
  omega

theorem odd_mod {D : ℕ} (l : 0 < D) : odd.read D % 2 = 1 := by
  change (D - (D+1)%2)%2 = 1
  omega

end Window
end ScalarActions
end ReturnComparison.Gaussian
