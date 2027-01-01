import Gaussian.OrbitComponents
import GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Theorems

/-! Remove the auxiliary analytic and geometric predicates on the
Gaussian side. Theorems apply to every presentation of every cover
with the original Frobenius test, in particular every Base. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}

theorem presentation_data (a : φ.PresentsCover N α) (h : CoversGal N γ) :
    ∃ (κ : Measure Z) (E : Zeros.Energy Z) (S : Zeros.Spectrum Z),
      Cone.Arithmetic α κ ∧ Setting E κ S γ := by
  obtain ⟨Λ',_,R,κ,k,G⟩ := a.globalCurve
  have := Zeros.riemann Main.riemann
  obtain ⟨S,b⟩ := (matches_of_cover R h).setting k
  exact ⟨κ,_,S,⟨a.algClosed N.act.constants_le,G,S,⟨_,k,b.gives⟩,b.integral⟩,b⟩

def AllPoints (α : Translations L Z) (γ : Z →ₜ* GalQ) (p : Nat.Primes) : Prop :=
  (∃ o : α.Place, o.IsOver p) ∧
  (∀ o : α.Place, o.IsOver p → Nonempty o.Completion) ∧
  (∀ x y : α.Place, x.IsOver p → y.IsOver p → ∃ z : Z, z • x = y) ∧
  (∃! f, GeometricMarks α γ p f) ∧
  ∀ f, GeometricMarks α γ p f →
    (∀ x : {o : α.Place // o.IsOver p}, Carries γ x.val.D p (f x)) ∧
    (∀ v : AlgebraicPrime, v.p = p → ∃ x, f x = v) ∧
    ∀ (x : {o : α.Place // o.IsOver p}) (C : x.val.Completion) (j : ℕ), 0 < j →
      (atDegree (C.measure p) p j).map γ = ENNReal.ofReal (Real.log p) • sliceKernel j (f x)

theorem all_points (a : φ.PresentsCover N α) (h : CoversGal N γ) (p : Nat.Primes) :
    AllPoints α γ p := by
  obtain ⟨κ,E,S,A,data⟩ := presentation_data a h
  have sur := cover_onto h
  exact ⟨A.exists_place p,fun o _ => A.nonempty_completion o,fun _ _ => A.conjugate,
    geometric_marking A data sur p,fun _ => geometric_comparison A data sur p⟩

theorem base_points (B : AbelianMotives.Base) :
    ∃ (K : Type) (_ : CField K) (β : Translations K B.Z) (ψ : OpsIn K B.L₀),
      ψ.PresentsCover B.E.toCover β ∧ ∀ p : Nat.Primes, AllPoints β B.E.galois p := by
  have := B.ground.large
  obtain ⟨K,_,β,ψ,a⟩ := exists_presentsCover B.E.toCover
  exact ⟨K,_,β,ψ,a,all_points a ((cover_iff B.R).mpr B.tied.isMatch)⟩

end ReturnComparison.Gaussian
