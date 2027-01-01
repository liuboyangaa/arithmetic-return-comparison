import Gaussian.Layers

/-! The maps in a tower do not depend on the lifts used to define
them. They agree with valuation restriction on every intermediate
presentation, and intertwine the actual quotient homomorphisms. -/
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

variable {a : φ.PresentsCover N α}

namespace Layer
variable {A B C : Layer a}

def drop (_h : A.lower.field ≤ B.lower.field) (y : B.acts.Place) : A.acts.Place :=
  A.read (B.onto y).choose

theorem drop_read (h : A.lower.field ≤ B.lower.field) (x : α.Place) :
    drop h (B.read x) = A.read x :=
  reads_mono h (B.onto (B.read x)).choose_spec

theorem drop_comp (k : B.lower.field ≤ C.lower.field) (h : A.lower.field ≤ B.lower.field)
    (y : C.acts.Place) : drop h (drop k y) = drop (h.trans k) y := by
  obtain ⟨x,rfl⟩ := C.onto y
  rw [drop_read,drop_read,drop_read]

theorem drop_self (y : A.acts.Place) : drop le_rfl y = y := by
  obtain ⟨x,rfl⟩ := A.onto y
  exact drop_read le_rfl x

theorem drop_lies (h : A.lower.field ≤ B.lower.field) {j : A.field →ₒ B.field}
    (e : OverMap B.present A.present j) (y : B.acts.Place) : LiesOver j y (drop h y) := by
  obtain ⟨x,rfl⟩ := B.onto y
  rw [drop_read]
  intro u
  have eq : B.incl (j u) = A.incl u := φ.toOpHom.injective
    ((B.agrees _).trans ((e u).trans (A.agrees u).symm))
  rw [← B.lies x,eq,A.lies x]

omit [Integers.Large Λ] in
theorem proj_comp {π : Onto B.group A.group} (r : Restricts B.lower A.lower π)
    (z : Z) : π (B.proj z) = A.proj z := by
  apply eq_of_act A.lower
  · rw [π.pos_hom,B.proj.pos_hom,A.proj.pos_hom]
  intro ι _ X w
  rw [r.act w,A.restricts.act w,B.restricts.act (r.mem.mp w).1]

theorem drop_moves (h : A.lower.field ≤ B.lower.field) {π : Onto B.group A.group}
    (r : Restricts B.lower A.lower π) (u : B.group) (y : B.acts.Place) :
    drop h (u • y) = π u • drop h y := by
  obtain ⟨x,rfl⟩ := B.onto y
  obtain ⟨z,rfl⟩ := B.proj.surjective u
  rw [← B.moves,drop_read,A.moves,drop_read,proj_comp r]

end Layer

end ReturnComparison.Gaussian
