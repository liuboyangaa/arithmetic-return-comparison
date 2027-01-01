import Gaussian.SingleGap

/-! The intrinsic comparison uses all rational fibres. In this file
r indexes a rational prime OR infinity through the original natOf. -/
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


def SameReadings (A B : Zones L) (a : GalQ) : Prop :=
  ∀ r : Nat.Primes, A.D.ord r =ᵐ[volume] B.D.ord r ∧
    ∀ᵐ w ∂placesOver A.D r, a • A.pri (r,w) = B.pri (r,w)

theorem aligned_readings (h : Aligned M N a) : SameReadings A B a := by
  intro r
  have k : A.D.ord r =ᵐ[volume] B.D.ord r :=
    ord_local_eq (aligned_weight h (natOf_spec r))
  have l : placesOver A.D r = placesOver B.D r :=
    withDensity_congr_ae (k.mono fun _ t => congrArg ENNReal.ofReal t)
  refine ⟨k,?_⟩
  have j := ae_liesOver B.D r
  rw [← l] at j
  filter_upwards [ae_liesOver A.D r,j] with w p q
  exact aligned_selects h (A.selects_prime_of_liesOver (ω := (r,w)) p)
    (B.selects_prime_of_liesOver (ω := (r,w)) q)

theorem reading_pointwise (h : SameReadings A B a) :
    ∀ᵐ w : L.Place, ∀ r : Nat.Primes, A.D.ord r w = B.D.ord r w ∧
      HasOrder w (A.D.div r) (A.D.ord r w) ∧ HasOrder w (B.D.div r) (B.D.ord r w) ∧
      (0 < A.D.ord r w → a • A.pri (r,w) = B.pri (r,w)) := by
  refine ae_all_iff.mpr fun r => ?_
  obtain ⟨e,m⟩ := h r
  rw [placesOver,ae_withDensity_iff (measurable_order (A.D.div r)).ennreal_ofReal] at m
  filter_upwards [e,m,ae_hasOrder (A.D.div_nonneg r),ae_hasOrder (B.D.div_nonneg r)]
    with w t l p q
  exact ⟨t,p,q,fun c => l (ENNReal.ofReal_pos.mpr c).ne'⟩

end Scalars
end ReturnComparison.Gaussian
