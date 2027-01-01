import Gaussian.WithoutCurve
import Gaussian.Ambiguity

/-! Compatibility with an independently given arithmetic matrix
system after any extension. Tied is needed for just one anchor.
It is not assumed for the other markings or at 2 or 3. -/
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
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


theorem independent_fields (s : Spread Θ Θ.primes) (t : Tied A R.curve γ)
    (f : Ext Ω P) (G : Arith P) (k : Fits G.W (zonesMap A f)) :
    ∀ B : Zones Ω, Fits G.W (zonesMap B f) → ∀ p,
      B.primes.ord p =ᵐ[volume] R.curve.ord p ∧ Stable γ R.curve B p := by
  let H := replace_theta G (coarse_of_tied s t f G k)
  obtain ⟨a,j⟩ := aligned_family (G := H) f s t.isMatch rfl
  have y := conjugate_matches t.isMatch (Scalars.twisted_eq γ a)
  have g := tied_unique t (exact_tied t y (fun p _ => (j A k p).2))
  rw [g]
  exact j

theorem independent_base (C : Base) (f : Ext C.L P) (G : Arith P)
    (k : Fits G.W (zonesMap C.zones f)) : ExactBase C := by
  have := C.ground.large
  exact independent_fields C.spread C.tied f G k _ k

end Independent
end ReturnComparison.Gaussian
