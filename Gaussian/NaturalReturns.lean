import Gaussian.RecoveredSpaces

/-! A restriction between marked covers transports every geometric
mark and every positive-step probability by the same unique inner
change of coordinates. There is no independent alignment per prime. -/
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
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {δ : Y →ₜ* GalQ} {w : AlgebraicPrime} {g : GalQ}

theorem kernel_transport (hp : v.p.Prime) (j : ℕ) (g : GalQ) :
    (sliceKernel j v).map (fun u => g*u*g⁻¹) = sliceKernel j (g • v) := by
  rw [kernel_conj j hp,kernel_eq j hp,cosetLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem place_transport (k : TowerAction α β q i) (e : LiesOver i x y)
    (l : ∀ z, δ (q z) * g = g * γ z)
    (m : Carries γ x.D p v) (n : Carries δ y.D p w) : w = g • v := by
  apply detects_mark n
  intro u a
  obtain ⟨z,b,rfl⟩ := (e.periods k).ge a
  change δ (q z) • (g • v) = g • v
  rw [← mul_smul,l,mul_smul,carries_fixed m b]

def NaturalReturns (α : Translations L Z) (β : Translations K Y) (i : K →ₒ L)
    (γ : Z →ₜ* GalQ) (δ : Y →ₜ* GalQ) (g : GalQ) : Prop :=
  ∀ (p : Nat.Primes) (x : α.Place) (y : β.Place), LiesOver i x y → x.IsOver p →
    (∀ v w, Carries γ x.D p v → Carries δ y.D p w → w = g • v) ∧
    ∀ (C : x.Completion) (F : y.Completion) (j : ℕ), 0 < j →
      (atDegree (C.measure p) p j).map (fun z => g * γ z * g⁻¹) =
        (atDegree (F.measure p) p j).map δ

theorem natural_returns (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) (e : OverMap φ ψ i) (h : CoversGal N γ) (k : CoversGal M δ) :
    ∃! g : GalQ, (∀ z, δ (q z) * g = g * γ z) ∧ NaturalReturns α β i γ δ g := by
  obtain ⟨g,t,u⟩ := on_morphism k h (restriction_morphism r)
  have l := towerAction a b r e
  refine ⟨g,⟨t,fun p x y f hx => ⟨fun _ _ => place_transport l f t,?_⟩⟩,
    fun _ m => u _ m.1⟩
  intro C F j n
  have hy := (f.over l).mp hx
  obtain ⟨_,_,_,A,d⟩ := presentation_data a h
  obtain ⟨_,_,_,B,d'⟩ := presentation_data b k
  obtain ⟨v,m,_⟩ := geometric_returns A d (cover_onto h) hx
  obtain ⟨w,m',_⟩ := geometric_returns B d' (cover_onto k) hy
  have eq := place_transport l f t m m'
  have me : Measurable (fun u : GalQ => g*u*g⁻¹) := by fun_prop
  have mγ : Measurable γ := γ.continuous.measurable
  rw [← Function.comp_def (fun u : GalQ => g*u*g⁻¹) γ,
    ← Measure.map_map me mγ,completion_exact A d hx C n m,
    completion_exact B d' hy F n m',Measure.map_smul _ me.aemeasurable,
    kernel_transport m.2.choose,eq]

end ReturnComparison.Gaussian
