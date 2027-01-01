import Gaussian.LineHeight

/-! The Gaussian degree need only be nonnegative. Vanishing on a
positive divisor kills its continuous local orders everywhere. -/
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

variable [Sheaves L] [Places L] {v : L.Place}

theorem null_order (p : 0 ≤ U) (h : ddeg U = 0) (v : L.Place) :
    ordAt U v = 0 := by
  apply eq_of_ae_place (g := fun _ => 0) (continuous_ordAt U).continuousAt continuousAt_const
  have e : order U =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (order_nonneg U) (integrable_order U)).mp
      ((integral_order p).trans h)
  filter_upwards [ae_ordAt U,e] with x k t
  simp [k,t]

theorem order_le (p : 0 ≤ U) (t : U ≤ V) (v : L.Place) : ordAt U v ≤ ordAt V v := by
  have e := ordAt_inf p (p.trans t) v
  rw [inf_eq_left.mpr t] at e
  exact min_eq_left_iff.mp e.symm

theorem invisible_change (h : ddeg ((U-V) ⊔ 0) = 0) (v : L.Place) :
    ordAt (U ⊔ 0) v ≤ ordAt (V ⊔ 0) v := by
  have b : U ⊔ 0 ≤ (V ⊔ 0) + ((U-V) ⊔ 0) :=
    sup_le (by
      rw [add_comm,← sub_le_iff_le_add]
      exact le_sup_of_le_left (sub_le_sub_left le_sup_left _))
      (add_nonneg le_sup_right le_sup_right)
  simpa [ordAt_add le_sup_right le_sup_right, null_order le_sup_right h] using
    order_le le_sup_right b v

end Scalars

end ReturnComparison.Gaussian
