import Gaussian.ComparePrices

/-! Signed orders give an exact integral formula even though the
original order laws are only required for effective divisors. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Places
open GaussianFoundations.Motives (ae_hasOrder)
open GaussianFoundations.Large (Same)
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology MeasureTheory
namespace Independent
open Scalars
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {A C : Zones Ω}
    {V W : Ω.Div} {x : Qbar} {p : Nat.Primes}

def signed (V : Ω.Div) (v : Ω.Place) := order (V ⊔ 0) v - order ((-V) ⊔ 0) v

theorem integrable_signed (V : Ω.Div) : Integrable (signed V) :=
  (integrable_order _).sub (integrable_order _)

theorem integral_price (a : 0 ≤ V) (b : 0 ≤ W) :
    shortfall V W = ∫ v, (order V v - min (order V v) (order W v)) := by
  unfold shortfall
  rw [map_sub,← integral_order a,← integral_order (le_inf a b),
    ← integral_sub (integrable_order _) (integrable_order _)]
  exact integral_congr_ae ((order_inf a b).mono fun v h => congrArg (order V v - ·) h)

theorem integral_distance (a : 0 ≤ V) (b : 0 ≤ W) :
    ddeg |V - W| = ∫ v, |order V v - order W v| := by
  have h : |V - W| = V - V ⊓ W + (W - W ⊓ V) := by
    ext i
    simp
    grind
  have j (D E : Ω.Div) : Integrable (fun v => order D v - min (order D v) (order E v)) :=
    (integrable_order D).sub ((integrable_order D).inf (integrable_order E))
  rw [h,map_add]
  change shortfall V W + shortfall W V = _
  rw [integral_price a b,integral_price b a,← integral_add (j _ _) (j _ _)]
  apply integral_congr_ae
  filter_upwards with v
  grind

theorem signed_distance (V W : Ω.Div) :
    ddeg |V - W| = ∫ v, |signed V v - signed W v| := by
  have l (X : Ω.Div) : X ⊔ 0 - ((-X) ⊔ 0) = X := posPart_sub_negPart X
  have k : (V ⊔ 0 + ((-W) ⊔ 0)) - (W ⊔ 0 + ((-V) ⊔ 0)) = V - W := by
    calc
      _ = (V ⊔ 0 - ((-V) ⊔ 0)) - (W ⊔ 0 - ((-W) ⊔ 0)) := by abel
      _ = _ := by rw [l,l]
  rw [← k,integral_distance (add_nonneg le_sup_right le_sup_right)
    (add_nonneg le_sup_right le_sup_right)]
  apply integral_congr_ae
  filter_upwards [order_add (show 0 ≤ V ⊔ 0 from le_sup_right)
    (show 0 ≤ (-W) ⊔ 0 from le_sup_right),order_add (show 0 ≤ W ⊔ 0 from le_sup_right)
    (show 0 ≤ (-V) ⊔ 0 from le_sup_right)] with v i j
  simp only [i,j,signed]
  congr 1
  abel

end Independent
end ReturnComparison.Gaussian
