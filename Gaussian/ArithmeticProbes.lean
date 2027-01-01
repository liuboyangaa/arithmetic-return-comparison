import Gaussian.CommonReadout

/-! An independent family of matrix charts supplies the cover and the
marked observations. Only rational prime divisors are on the theta side. -/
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

variable [Sheaves Ω] [Places Ω] {Ψ : Integers.Theta Ω} {τ : Scale}
    {W : AllFields τ Ω} {M : Cover Ψ (.prod GalQ)} {A : Zones Ω}

theorem selects_of_fits (k : Fits W A)
    (f : AtPrimes W.splitting M.act.periods (Flow.snd GalQ))
    (p : Nat.Primes) : SelectsOn A M p := by
  filter_upwards [k.ae_selects_prime_eq_of_fits p,ae_mark A p,
    (Integers.placesOver_ac ..).ae_le (f.isFrob p)] with v l m h
  have s := l _ ((m _).mpr rfl)
  exact h _ s.1 s.2

theorem arithmetic_probes (G : Arith Ω) (e : G.Θ = Ψ) (k : HasCurve Ψ) :
    Periods Ψ ∧ (∃ M : Cover Ψ (.prod GalQ), TrueFrobenius M ∧
      ∀ A : Zones Ω, Fits G.W A → ∀ p, SelectsOn A M p) := by
  subst Ψ
  have n : ∃ M : Cover G.Θ (.prod GalQ),
      AtPrimes G.W.splitting M.act.periods (Flow.snd GalQ) :=
    GaussianVarieties.Ground.transfer
      (P := fun _ _ _ _ _ W Θ => ∃ M : Cover Θ (.prod GalQ),
        AtPrimes W.splitting M.act.periods (Flow.snd GalQ)) ⟨_,atPrimes_tower⟩ k
  have r : Periods G.Θ := GaussianVarieties.Ground.transfer
    (P := fun _ _ _ _ _ _ Θ => Periods Θ) periods_ground k
  obtain ⟨U,f⟩ := n
  exact ⟨r,U,f.trueFrobenius G.primes_eq,fun _ h => selects_of_fits h f⟩

end Independent

end ReturnComparison.Gaussian
