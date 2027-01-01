import Gaussian.TrialRational

/-! The numerical error as a function on the *one* compact Galois
group is locally constant for each clopen test. -/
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
    {R : Realisation N Ω} {P : Lin} [World P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime} {C : Zones P}

def risk (R : Realisation N Ω) (γ : Z →ₜ* GalQ) (A : Zones Ω) (t : Test) (a : GalQ) : ℝ :=
  (weight (t.div A) (misses R.ext N (markedBand (Scalars.twisted γ a) t.p t.B))).toReal

omit [Integers.Large L] [Sheaves L] [Places L] in
theorem risk_locally (R : Realisation N Ω) (γ : Z →ₜ* GalQ) (A : Zones Ω) (t : Test)
    (a : GalQ) : ∀ᶠ b in 𝓝 a, risk R γ A t b = risk R γ A t a := by
  obtain ⟨U,k⟩ := t.loc
  have l : ∀ᶠ b in 𝓝 a, b * a⁻¹ ∈ U :=
    (show Continuous (fun b => b * a⁻¹) by fun_prop).continuousAt
      (U.isOpen.mem_nhds (by simp))
  filter_upwards [l] with b e
  have q : (t.move (b * a⁻¹)).B = t.B := Set.ext fun v => iff_of_eq (k _ e v)
  have d := band_move γ a (b * a⁻¹) t
  rw [inv_mul_cancel_right,q] at d
  unfold risk
  rw [d]

omit [Integers.Large L] [Sheaves L] [Places L] in
theorem loss_eq {a : GalQ} (k : Balance R (Scalars.twisted γ a) f C)
    (e : ∀ p, Same (A.primes.div p) ((R.ext.weak.primes Θ.primes).div p))
    (b : GalQ) (t : Test) :
    cost A f C b t = risk R γ A t (b*a) := by
  have n := A.div_nonneg (simple_oneOn t.p t.loc) (oneOn_nonneg _ _)
  have l : t.div A ≤ A.primes.div t.p :=
    A.div_mono (simple_oneOn t.p t.loc) (simple_over _) (oneOn_le _ _)
  unfold risk
  rw [band_move,k t.p _ (t.move b).loc A.primes (t.div A) n l (e _),
    ENNReal.toReal_ofReal (shortfall_nonneg ..)]
  rfl

end Independent
end ReturnComparison.Gaussian
