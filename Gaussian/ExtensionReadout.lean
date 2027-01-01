import Gaussian.SwapFamily
import Gaussian.CommonReadout

/-! The conjugator is chosen before the marking, prime, row, and
operator. The auxiliary extension need not realize the lower cover. -/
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


open GaussianFoundations.Large (Same)
variable {Ψ : Integers.Theta P} {M : Cover Ψ (.prod GalQ)}

theorem readout_from_extension (f : Ext Ω P)
    (d : SameField (Θ.map (f.comp R.ext).weak) Ψ)
    (w : ∀ p, Same (Ψ.primes.div p) ((f.comp R.ext).weak.primes Θ.primes |>.div p))
    (r : Periods Ψ) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches γ R.curve) (m : TrueFrobenius M) :
    ∃ a : GalQ, ∀ (A : Zones Ω) (p : Nat.Primes),
      A.primes.ord p =ᵐ[volume] R.curve.ord p →
      Same (Ψ.primes.div p) ((zonesMap A f).primes.div p) →
      SelectsOn (zonesMap A f) M p →
      Stable (Scalars.twisted γ a) R.curve A p := by
  obtain ⟨V,U,k⟩ := CountablyMany.exists_absolute Ψ
  have i := absolute_contains (swap_absolute d.symm k) N
  obtain ⟨b,e⟩ := continuous_above i
  obtain ⟨t,u,l⟩ := true_readout k m
  have z := readout_after i e s h (swap_steps d.symm r w U)
  obtain ⟨a,g,_⟩ := (cover_projection_iff z).mp (swap_readout d.symm l)
  have j (v : V) : Flow.snd GalQ (t v) = Scalars.twisted γ a (b v) :=
    eq_mul_inv_iff_mul_eq.mpr (g v)
  refine ⟨a,fun A p o v u' => ?_⟩
  apply returns_down s (conjugate_matches h (Scalars.twisted_eq γ a)) o i e
  have step := lift_steps r U p
  rw [same_law v] at step
  filter_upwards [step,u'] with x ⟨y,c,n⟩ f'
  exact ⟨y,c,n,j y ▸ f' _ (u.period c) ((t.pos_hom y).trans n)⟩

end Independent
end ReturnComparison.Gaussian
