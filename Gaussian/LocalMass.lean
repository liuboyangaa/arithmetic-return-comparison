import Gaussian.IntegerTimes

/-! The complete projected measure away from the identity on every
Borel set. The target may in particular be the absolute group itself
or a finite observation. -/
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

variable {A : y.Completion} {B : x.Completion}

open QuaternionForms.Ram
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Set (ℝ × G)} {f : GalQ →ₜ* G} {U : Set G}

variable [Fact (p : ℕ).Prime]

def localMass (p : Nat.Primes) [Fact (p : ℕ).Prime] (hp : v.p.Prime)
    (f : GalQ →ₜ* G) (V : Set (ℝ × G)) : ℤ → ℝ≥0∞
  | .ofNat 0 => ENNReal.ofReal (Real.log p) *
      ∫⁻ r in Ioi (-1:ℝ), prob ((upperGroup p v r).map f.toMonoidHom) (Prod.mk (0:ℝ) ⁻¹' V)
  | .ofNat (j+1) => ENNReal.ofReal (Real.log p) * observedCoset f hp (j+1)
      (Prod.mk ((↑(j+1:ℕ):ℝ) * Real.log p) ⁻¹' V)
  | .negSucc j => ENNReal.ofReal (((p:ℝ)^(j+1))⁻¹ * Real.log p) *
      ((observedCoset f hp (j+1)).map Inv.inv)
        (Prod.mk (-((↑(j+1:ℕ):ℝ) * Real.log p)) ⁻¹' V)

theorem finite_measure_formula (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v) (hp : v.p.Prime)
    (f : GalQ →ₜ* G) (j : MeasurableSet V) (k : (0,1) ∉ V) :
    (B.measure p).map (clockLabel γ f) V = ∑' l : ℤ, localMass p hp f V l := by
  obtain ⟨_,_,_,A,_⟩ := presentation_data a h
  rw [Measure.map_apply (clock_meas γ f) j,total_by_degree (degree_support A n B) V j γ f]
  apply tsum_congr
  have g : Measurable (f ∘ γ) := f.continuous.measurable.comp γ.continuous.measurable
  intro l
  match l with
  | .ofNat 0 =>
    have e : stamp p (.ofNat 0) = 0 := by simp [stamp]
    rw [e]
    exact zero_projection a h n B m f (measurable_prodMk_left j) k
  | .ofNat (r+1) =>
    have e : stamp p (.ofNat (r+1)) = (↑(r+1:ℕ):ℝ) * Real.log p := by simp [stamp]
    have b := measurable_prodMk_left (x := (↑(r+1:ℕ):ℝ) * Real.log p) j
    rw [e,← Measure.restrict_apply (g b),← Measure.map_apply g b]
    change (atDegree (B.measure p) p (r+1)).map (f ∘ γ) _ = _
    rw [positive_projection a h n B m hp f (Nat.succ_pos _),Measure.smul_apply]
    rfl
  | .negSucc r =>
    have e : stamp p (.negSucc r) = -((↑(r+1:ℕ):ℝ) * Real.log p) := by simp [stamp]; ring
    have b := measurable_prodMk_left (x := -((↑(r+1:ℕ):ℝ) * Real.log p)) j
    rw [e,← Measure.restrict_apply (g b),← Measure.map_apply g b,
      negative_projection a h n B m hp f (Nat.succ_pos _),Measure.smul_apply]
    rfl

end ReturnComparison.Gaussian
