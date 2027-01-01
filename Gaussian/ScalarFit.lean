import Gaussian.SimpleAgreement
import Gaussian.UniformDistance

/-! Each scalar may choose its own independent system and labelling.
This suffices to fix all finite tests on every independent system. -/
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
open Scalars
variable {x : Qbar}

def ScalarFit (A : Zones Ω) : Prop :=
  ∀ x : Qbar, x ≠ 0 → ∀ ε : ℝ, 0 < ε →
    ∃ (T : Trial A) (b : GalQ), T.distance false b x < ε

omit [Sheaves Ω] [Places Ω] in
theorem Trial.zero_scalars (T : Trial A) {b : GalQ} (e : ∀ t, T.loss b t = 0)
    (n : x ≠ 0) : T.distance false b⁻¹ x = 0 := by
  have u (v : AlgebraicPrime) (k : v.p = 0) : profile false x v = 0 := by simp [profile,k]
  have j := simple_agree (zero_tests T e) (simple_profile false n) u
  have eq : profile false (b⁻¹ x) = profile false x ∘ relabel (fun _ => b) := by
    funext v
    rfl
  rw [distance,eq]
  exact j

theorem every_system (s : Spread Θ Θ.primes) (h : Tied A R.curve γ)
    (u : Accurate γ R A) (T : Trial A) :
    ∃ b : GalQ, ∀ x : Qbar, x ≠ 0 → T.distance false b x = 0 := by
  obtain ⟨b,e⟩ := all_trials s h u T
  exact ⟨b⁻¹,fun _ n => T.zero_scalars e n⟩

theorem scalar_fit_iff (s : Spread Θ Θ.primes) (h : Tied A R.curve γ) :
    ScalarFit A ↔ RationalFrame A ∧ Accurate γ R A := by
  constructor
  · intro f
    apply (finite_fit_iff s h).mp
    by_contra d
    obtain ⟨x,ε,n,l,j⟩ := uniform_distance s h d
    obtain ⟨T,b,y⟩ := f _ n _ l
    exact y.not_ge (j T false b)
  · rintro ⟨k,u⟩ x n ε l
    obtain ⟨T⟩ := frame_iff.mp k
    obtain ⟨b,e⟩ := every_system s h u T
    exact ⟨T,b,(e _ n).trans_lt l⟩

theorem base_scalars (B : Base) :
    ScalarFit B.zones ↔ RationalFrame B.zones ∧ ExactBase B := by
  have := B.ground.large
  exact scalar_fit_iff B.spread B.tied

end Independent
end ReturnComparison.Gaussian
