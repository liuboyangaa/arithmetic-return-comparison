import Gaussian.RationalProbe

/-! A single scalar alignment forces the weights on all rational
fibres and the corresponding marks, with no assumptions on Tied. -/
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

theorem aligned_weight (h : Aligned M N a) {p : ℕ} (k : p = 0 ∨ p.Prime)
    (w : L.Place) : ordAt (A.div (oneOver p)) w = ordAt (B.div (oneOver p)) w := by
  obtain ⟨x,t,n,l,y,r⟩ := rational_probe k
  have e := aligned_response h n w
  rw [y a,r,A.div_smul t (simple_over p),B.div_smul t (simple_over p),
    Motives.ordAt_smul (A.over_nonneg p) l.le,Motives.ordAt_smul (B.over_nonneg p) l.le] at e
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr l).ne' ENNReal.ofReal_ne_top).mp e

theorem aligned_order (h : Aligned M N a) (p : Nat.Primes) :
    A.primes.ord p =ᵐ[volume] B.primes.ord p :=
  ord_local_eq (aligned_weight h (.inr p.property))

theorem aligned_measure (h : Aligned M N a) (p : Nat.Primes) :
    placesOver A.primes p = placesOver B.primes p :=
  withDensity_congr_ae ((aligned_order h p).mono fun _ k => congrArg ENNReal.ofReal k)

theorem aligned_mark (h : Aligned M N a) (p : Nat.Primes) :
    ∀ᵐ w ∂placesOver B.primes p, a • mark A p w = mark B p w := by
  have i := ae_mark A p
  rw [aligned_measure h p] at i
  filter_upwards [i,ae_mark B p] with w l r
  exact aligned_selects h ((l _).mpr rfl) ((r _).mpr rfl)

end Scalars
end ReturnComparison.Gaussian
