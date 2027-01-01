import Gaussian.SelectsOn

/-! A SINGLE change of Galois coordinates for all markings read by
an independent arithmetic cover, with no preassigned arrows. -/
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

variable [Sheaves Ω] [Places Ω] [Integers.Large Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {K : Cover (Θ.map R.ext.weak) Y} {q : Y →ₜ* Z}

variable {M : Cover (Θ.map R.ext.weak) (.prod GalQ)}

theorem common_readout (r : Periods (Θ.map R.ext.weak)) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches γ R.curve) (m : TrueFrobenius M) :
    ∃ a : GalQ, ∀ (A : Zones Ω) (p : Nat.Primes),
      A.primes.ord p =ᵐ[volume] R.curve.ord p → SelectsOn A M p →
      Stable (Scalars.twisted γ a) R.curve A p := by
  obtain ⟨V,U,k⟩ := CountablyMany.exists_absolute (Θ.map R.ext.weak)
  have i := absolute_contains k N
  obtain ⟨b,e⟩ := continuous_above i
  obtain ⟨f,d,l⟩ := true_readout k m
  obtain ⟨a,g,_⟩ := (cover_projection_iff (readout_up i e r s h)).mp l
  have j (u : V) : Flow.snd GalQ (f u) = Scalars.twisted γ a (b u) := by
    exact eq_mul_inv_iff_mul_eq.mpr (g u)
  have y := conjugate_matches h (Scalars.twisted_eq γ a)
  exact ⟨a,fun _ p => stable_of_above i e d j r s y p⟩

end Independent

end ReturnComparison.Gaussian
