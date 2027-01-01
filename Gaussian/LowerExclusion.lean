import Gaussian.Shortfall

/-! The lower failures cover the original rows up to a null set.
This is the direction requiring uniqueness of the reconstructed prime. -/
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


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime}
variable {V : Ω.Div}

theorem no_overlap (s : Spread Θ Θ.primes) (h : Conductors.Matches γ R.curve)
    (a : 0 ≤ V) (l : order V ≤ᵐ[volume] (R.ext.weak.primes Θ.primes).ord p)
    (B : Set AlgebraicPrime) :
    ENNReal.ofReal (ddeg V) ≤ weight V (misses R.ext N (markedBand γ p B)) +
      weight V (misses R.ext N (markedBand γ p Bᶜ)) := by
  rw [← weight_total a]
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  have m : weight V ≤ curveLaw R.curve p := by
    rw [← spread_law s R p]
    apply withDensity_mono
    exact l.mono fun _ k => ENNReal.ofReal_le_ofReal k
  filter_upwards [(Measure.absolutelyContinuous_of_le m).ae_le (exact_row_periods s R p),
    (Measure.absolutelyContinuous_of_le m).ae_le (gaussian_return h p)] with v r ⟨u,g,_⟩ _
  change (¬ ∃ z ∈ markedBand γ p B, fixes R.ext N v z) ∨ ¬ ∃ z ∈ markedBand γ p Bᶜ, fixes R.ext N v z
  by_contra k
  obtain ⟨x,⟨w,f,i,n⟩,y⟩ := not_not.mp fun b => k (.inl b)
  obtain ⟨x',⟨w',f',i',n'⟩,y'⟩ := not_not.mp fun b => k (.inr b)
  have e := marks_unique one_pos (frob_marks g.1 (first_of_realizes g x ((r x).mp y) w)) i
  have e' := marks_unique one_pos (frob_marks g.1 (first_of_realizes g x' ((r x').mp y') w')) i'
  exact n' ((e.symm.trans e') ▸ n)

end Independent
end ReturnComparison.Gaussian
