import Gaussian.EvaluatedMark

/-! Compute the point of every actual layer directly from the same
row, without choosing any periodic return or arithmetic embedding. -/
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

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

def ReadsRow (ψ : OpsIn K Λ) (R : Realisation N Ω) (u : Ω.Place) (y : β.Place) : Prop :=
  ∀ b : K, b ∈ y.z.finite ↔ ∃ d, HasValue (rowPoint R u).toSpec (ψ b) d

omit [Integers.Large Λ] in
theorem reads_unique {x : β.Place} (h : ReadsRow ψ R u x) (k : ReadsRow ψ R u y) :
    x = y :=
  Place.ext_finite (CSubring.ext fun b => (h b).trans (k b).symm)

omit [Integers.Large Λ] in
theorem reads_at (a : φ.PresentsCover N α) (e : Evaluates φ R u x) :
    ReadsRow φ R u x := by
  obtain ⟨_,_,z,ψ,h⟩ := row_special a R u
  have l : z.finite = x.z.finite :=
    (congrArg Special.finite ((evaluates_iff h).mp e).symm).trans (Special.finite_map ..)
  intro b
  rw [← l]
  exact ⟨fun m => ⟨_,h.hasValue m⟩,fun ⟨_,k⟩ => ((h ..).mp k).1⟩

omit [Integers.Large Λ] in
theorem reads_below (a : φ.PresentsCover N α) (e : Evaluates φ R u x)
    (m : OverMap φ ψ i) : ReadsRow ψ R u y ↔ LiesOver i x y := by
  have h (b : K) : i b ∈ x.z.finite ↔ ∃ d, HasValue (rowPoint R u).toSpec (ψ b) d := by
    rw [reads_at a e,m b]
  exact ⟨fun r b => (h b).trans (r b).symm,fun r b => (r b).symm.trans (h b)⟩

namespace Layer
variable {a : φ.PresentsCover N α} {I : Type*} (J : I → Layer a)

theorem reads_layer (A : Layer a) (e : Evaluates φ R u x) (y : A.acts.Place) :
    ReadsRow A.present R u y ↔ A.read x = y :=
  ⟨fun k => (A.lies x).unique ((reads_below a e A.agrees).mp k),
    fun l => l ▸ (reads_below a e A.agrees).mpr (A.lies x)⟩

theorem row_family (e : Evaluates φ R u x) :
    ∃! y : Family J, ∀ i, ReadsRow (J i).present R u (y.val i) := by
  refine ⟨record J x,fun i => (reads_layer (J i) e _).mpr rfl,fun y b => ?_⟩
  exact Subtype.ext (funext fun i => ((reads_layer (J i) e _).mp (b i)).symm)

theorem lie_row (a : φ.PresentsCover N α) (m : R.curve.stab u ≠ ⊥) (x : α.Place) :
    Evaluates φ R u x ↔
      ∀ i, ReadsRow (lieSystem a i).present R u ((lieSystem a i).read x) := by
  obtain ⟨y,e,l⟩ := periodic_evaluation a R m
  simp_rw [reads_layer _ e]
  refine ⟨fun k _ => congrArg _ (l x k).symm,fun f => ?_⟩
  have b : y = x := (lie_bijective a).injective (Subtype.ext (funext f))
  exact b ▸ e

theorem finite_row [Motives.HasReadings Λ] (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (e : Evaluates φ R u x) (w : α.Place) :
    (∀ i, ReadsRow (finiteSystem a i).present R u ((finiteSystem a i).read w)) ↔
      ∃ z : Z, Z.pos z = 0 ∧ γ z = 1 ∧ z • x = w := by
  simp_rw [reads_layer _ e]
  rw [← show record (finiteSystem a) x = record (finiteSystem a) w ↔
    ∀ i, (finiteSystem a i).read x = (finiteSystem a i).read w from
      ⟨fun k => congrFun (congrArg Subtype.val k),fun k => Subtype.ext (funext k)⟩,
    finite_fibres h]

end Layer

end ReturnComparison.Gaussian
