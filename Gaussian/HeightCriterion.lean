import Gaussian.ReadingsOrder

/-! The converse is important for checking whether a proposed
alignment hypothesis already contains a desired conclusion. -/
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
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_hasOrder ae_liesOver)

theorem equal_cost_zero (p : 0 ≤ U) (q : 0 ≤ V)
    (e : order U =ᵐ[volume] order V) : ddeg ((U-V) ⊔ 0) = 0 := by
  have k : U - U ⊓ V = (U-V) ⊔ 0 := by
    rw [sub_inf,sub_self,sup_comm]
  rw [← k,map_sub,sub_eq_zero,← integral_order p,← integral_order (le_inf p q)]
  apply integral_congr_ae
  filter_upwards [e,order_inf p q] with w l r
  simp [r,l]

theorem signed_cost_zero
    (p : order (U ⊔ 0) =ᵐ[volume] order (V ⊔ 0))
    (q : order ((-U) ⊔ 0) =ᵐ[volume] order ((-V) ⊔ 0)) :
    ddeg ((U - V) ⊔ 0) = 0 := by
  have l (X : L.Div) : X ⊔ 0 - ((-X) ⊔ 0) = X := posPart_sub_negPart X
  have k : (U ⊔ 0 + ((-V) ⊔ 0)) - (V ⊔ 0 + ((-U) ⊔ 0)) = U - V := by
    calc
      _ = (U ⊔ 0 - ((-U) ⊔ 0)) - (V ⊔ 0 - ((-V) ⊔ 0)) := by abel
      _ = _ := by rw [l,l]
  rw [← k]
  apply equal_cost_zero (add_nonneg le_sup_right le_sup_right)
    (add_nonneg le_sup_right le_sup_right)
  filter_upwards [p,q,order_add (show 0 ≤ U ⊔ 0 from le_sup_right)
    (show 0 ≤ (-V) ⊔ 0 from le_sup_right),order_add (show 0 ≤ V ⊔ 0 from le_sup_right)
    (show 0 ≤ (-U) ⊔ 0 from le_sup_right)] with w i j m n
  simp [m,n,i,j]

theorem aligned_iff : Aligned M N a ↔ SameReadings A B a := by
  refine ⟨aligned_readings,fun h x n => ?_⟩
  have k := (map_ne_zero_iff a a.injective).mpr n
  have e := readings_response h (inv_ne_zero n)
  rw [map_inv₀,div_inv n,div_inv k] at e
  rw [distortion_eq _ _ n k]
  exact signed_cost_zero (readings_response h n) e

end Scalars
end ReturnComparison.Gaussian
