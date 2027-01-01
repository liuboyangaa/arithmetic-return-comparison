import Gaussian.BranchConjugacy

/-! A common target for all covers. The exceptional set of rational
primes is uniform over all branches, for each fixed field and character. -/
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

variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

open LanglandsGroupTheory
open Maass.Legs (CoverPoint)
namespace Spectrum
open MulAction
variable {z z' : Z} {H J : Subgroup GalQ} {T : Subgroup Z}

variable {n m : ℕ} {b : Branch}

def pointed (H : Subgroup GalQ) : Filter Branch :=
  Filter.comap Branch.p cofinite ⊓ 𝓟 {b | AtOne H b}

abbrev Readout (H : Subgroup GalQ) := Germ (pointed H) ℂ

theorem readout_eq {f g : Branch → ℂ} : (f : Readout H) = g ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ b : Branch, b.p = p → AtOne H b → f b = g b :=
  Germ.coe_eq.trans (eventually_inf_principal.trans eventually_comap)

open Classical in
def probe (α : Translations L Z) (γ : Z →ₜ* GalQ) (b : Branch) : Z :=
  if t : ∃ z, Marked α γ b z then t.choose else 1

open Classical in
def input (α : Translations L Z) (γ : Z →ₜ* GalQ) (H : Subgroup GalQ) (b : Branch) :
    above γ H :=
  if m : probe α γ b ∈ above γ H then ⟨_,m⟩ else 1

def observe (α : Translations L Z) (γ : Z →ₜ* GalQ) (H : Subgroup GalQ) :
    positive (above γ H) →+* Readout H where
  toFun χ := ↑(fun b => χ.val (input α γ H b))
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable [Integers.Large Λ]

theorem probe_marked (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (b : Branch) : Marked α γ b (probe α γ b) := by
  have e := marked_exists a h b
  rw [probe,dite_eq_left e]
  exact e.choose_spec

theorem input_eq (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (l : AtOne H b) : (input α γ H b).val = probe α γ b := by
  rw [input,dite_eq_left ((probe_marked a h b).mem l)]

theorem input_marked (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (l : AtOne H b) : Marked α γ b (input α γ H b) := by
  rw [input_eq a h l]
  exact probe_marked a h b

theorem all_inputs (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (oH : IsOpen (H : Set GalQ)) (χ : positive (above γ H)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ b : Branch, b.p = p → AtOne H b →
      ∀ u : above γ H, Marked α γ b u → χ.val u = χ.val (input α γ H b) := by
  obtain ⟨n,ρ,rfl⟩ := exists_rep χ
  filter_upwards [same_branch a h oH ρ Motives.Local.noSmall_unitary] with p k b e l u t
  obtain ⟨g,w⟩ := k _ e _ _ (input_marked a h l) t
  obtain ⟨_,r⟩ := w 1 (by simp)
  have eq : ρ u = ρ (g * input α γ H b * g⁻¹) := by simpa using r
  change tr (ρ u) = tr (ρ (input α γ H b))
  rw [eq,tr,tr,map_mul,Submonoid.coe_mul,Matrix.trace_mul_comm,
    ← Submonoid.coe_mul,← map_mul,inv_mul_cancel_left]

end Spectrum

end ReturnComparison.Gaussian
