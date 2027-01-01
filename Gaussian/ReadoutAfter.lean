import Gaussian.CompactBand

/-! Transport the Galois readout through an arbitrary extra extension.
There is no assumption that the original realization extends to P. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

open Set
variable [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P] [Integers.Large P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}

theorem readout_after (i : Contains (f.comp R.ext) N K)
    (a : ∀ y, LiesAbove (f.comp R.ext) N K y (q y)) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches γ R.curve)
    (j : ∀ p : Nat.Primes, ∀ᵐ v ∂placesOver (f.weak.primes (R.ext.weak.primes Θ.primes)) p,
       ∃ y ∈ K.act.periods v, LanglandsGroupTheory.IsFrobenius K p y) :
    CoversGal K (γ.comp q) := by
  intro U o
  obtain ⟨E,_,_,sub⟩ := Motives.GalQ.exists_field o
  have b := E.fixingSubgroup_isOpen
  obtain ⟨H,t,l,d⟩ := Integers.exists_lie_hom ((b.preimage (γ.comp q).continuous).mem_nhds
    (x := 1) (by simp))
  filter_upwards [LanglandsGroupTheory.eventually_conj K t.toContinuousMonoidHom l]
    with p k y m
  let w := γ (q y)
  have c := band_compact γ p (E.fixingSubgroup.isClosed_of_isOpen b) w
  have up : ∀ᵐ v ∂placesOver (f.weak.primes (R.ext.weak.primes Θ.primes)) p,
      ∃ z ∈ band γ p E.fixingSubgroup w, fixes (f.comp R.ext) N v z := by
    filter_upwards [j p] with v ⟨x,r,e⟩
    obtain ⟨g,u⟩ := k x y e m
    change t y = t (g * x * g⁻¹) at u
    refine ⟨_,⟨(a x).1.trans e.pos,γ (q g),?_⟩,fixes_above i a r⟩
    have z := d ((g*x*g⁻¹)⁻¹ * y) (by rw [map_mul,map_inv,u,inv_mul_cancel])
    change γ (q _) ∈ E.fixingSubgroup at z
    simpa only [SetLike.mem_coe,map_mul,map_inv,w] using z
  have dn := compact_descent _ p f c up
  rw [spread_law s R p] at dn
  have := Zeros.riemann Main.riemann
  have := positive_law h.arithmetic p
  obtain ⟨v,⟨z,⟨pos,g,dg⟩,o⟩,r,u,b,_⟩ :=
    (dn.and ((exact_row_periods s R p).and (gaussian_return h p))).exists
  have good : Motives.IsFrobenius p (γ z) :=
    (ShtukaTheory.AlgebraicPrime.isFrobenius_iff p.property).mpr
      ⟨_,b.1,first_of_realizes b z ((r z).mp o) pos⟩
  exact ⟨_,good.conj g,sub dg⟩

end Independent

end ReturnComparison.Gaussian
