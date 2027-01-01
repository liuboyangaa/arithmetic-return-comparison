import Motives.AbelianVarieties.Model.PrimeDivisors
import Gaussian.Cyclotomic

/-! Transfer the source measure from the auxiliary enumeration of places
to the actual prime divisors, before making any use of a chosen return. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory
open GaussianFoundations (Lin World Sheaves Places)
open GaussianFoundations.Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] (Z : Zones L) (p : Nat.Primes)

def mark (x : L.Place) : AlgebraicPrime := Z.pri (rationalPrimeOfIndex p, x)

theorem mark_prime (x : L.Place) : (mark Z p x).p = p := by
  rw [mark, Z.divisor_underlyingPrime_p]
  exact natOf_rpOf_of_prime (.inr p.property)

theorem mark_measurable : Measurable (mark Z p) :=
  Z.measurable_underlyingPrime.comp measurable_prodMk_left

theorem places_reindex : placesOver Z.primes p = placesOver Z.D (rationalPrimeOfIndex p) := by
  unfold placesOver
  rw [Z.div_rpOf_eq_primes_div]

theorem ae_mark :
    ∀ᵐ x ∂placesOver Z.primes p, ∀ u, Z.Selects x u ↔ u = mark Z p x := by
  rw [places_reindex]
  filter_upwards [GaussianFoundations.Motives.ae_liesOver Z.D (rationalPrimeOfIndex p)]
    with x hx u
  have s : Z.Selects x (mark Z p x) :=
    Z.selects_prime_of_liesOver (ω := (rationalPrimeOfIndex p, x)) hx
  exact ⟨fun h => h.unique s, fun e => e.symm ▸ s⟩

theorem mark_distribution :
    MeasurePreserving (mark Z p) (placesOver Z.primes p) (AlgebraicPrime.lawAt p) := by
  refine ⟨mark_measurable Z p, ?_⟩
  rw [places_reindex]
  refine (Z.map_prime_placesOver (rationalPrimeOfIndex p)).trans ?_
  rw [natOf_rpOf_of_prime (.inr p.property), AlgebraicPrime.volume_restrict (.inr p.property)]

/-- The same measure law holds for any version of the density agreeing
almost everywhere. This will be applied to the curve's own order. -/
theorem mark_curve {ord : L.Place → ℝ} (e : Z.primes.ord p =ᵐ[volume] ord) :
    MeasurePreserving (mark Z p) (volume.withDensity fun x => ENNReal.ofReal (ord x))
      (AlgebraicPrime.lawAt p) := by
  have he : placesOver Z.primes p = volume.withDensity fun x => ENNReal.ofReal (ord x) :=
    withDensity_congr_ae (e.mono fun _ h => congrArg ENNReal.ofReal h)
  rw [← he]
  exact mark_distribution Z p

end ReturnComparison.Gaussian
