import Gaussian.ScalarTest

/-! The two signs recover the full local response from graph heights.
Positive parts are taken before evaluating local orders. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}

theorem aligned_response (h : Aligned M N a) {x : Qbar} (n : x ≠ 0) (w : L.Place) :
    ordAt (A.div (logSize x ⊔ 0)) w =
      ordAt (B.div (logSize (a x) ⊔ 0)) w := by
  have k := (map_ne_zero_iff a a.injective).mpr n
  have b := h x n
  have c := h x⁻¹ (inv_ne_zero n)
  rw [map_inv₀,distortion_eq _ _ (inv_ne_zero n) (inv_ne_zero k),
    div_inv n,div_inv k,neg_sub_neg] at c
  rw [distortion_eq _ _ n k] at b
  rw [div_pos A (log_simple n),div_pos B (log_simple k)]
  exact le_antisymm (invisible_change b w) (invisible_change c w)

theorem ord_local_eq (e : ∀ w, ordAt U w = ordAt V w) :
    order U =ᵐ[volume] order V := by
  filter_upwards [ae_ordAt U,ae_ordAt V] with w l r
  have k := e w
  rw [l,r] at k
  exact (ENNReal.ofReal_eq_ofReal_iff (order_nonneg _ _) (order_nonneg _ _)).mp k

end Scalars
end ReturnComparison.Gaussian
