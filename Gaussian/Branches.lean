import Gaussian.PeriodPlace

/-! One simultaneous indexing set of pointed primes, independent of
the cover and independent of the field subgroup. -/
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

structure Branch where
  p : Nat.Primes
  v : AlgebraicPrime
  lies : v.p = p

def AtOne (H : Subgroup GalQ) (b : Branch) : Prop :=
  stabilizer GalQ b.v ≤ H

abbrev above (γ : Z →ₜ* GalQ) (H : Subgroup GalQ) := H.comap γ.toMonoidHom

theorem above_open (γ : Z →ₜ* GalQ) (oH : IsOpen (H : Set GalQ)) :
    IsOpen (above γ H : Set Z) := oH.preimage γ.continuous

def Marked (α : Translations L Z) (γ : Z →ₜ* GalQ) (b : Branch) (z : Z) : Prop :=
  Z.pos z = Real.log b.p ∧
    ∃ x : α.Place, x.IsOver b.p ∧ Carries γ x.D b.p b.v ∧ z ∈ x.D

variable {b : Branch}

theorem Marked.mem (k : Marked α γ b z) (l : AtOne H b) : z ∈ above γ H := by
  obtain ⟨_,_,_,m,n⟩ := k
  exact l (carries_fixed m n)

theorem Marked.step (k : Marked α γ b z) : Step α b.p z := by
  obtain ⟨e,x,h,_,m⟩ := k
  exact ⟨e,x,h,m⟩

variable [Integers.Large Λ]

theorem marked_exists (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (b : Branch) : ∃ z : Z, Marked α γ b z := by
  have A := all_points a h b.p
  obtain ⟨f,g,_⟩ := A.2.2.2.1
  obtain ⟨x,e⟩ := (A.2.2.2.2 f g).2.1 _ b.lies
  have m : Carries γ x.val.D b.p b.v := e ▸ (A.2.2.2.2 f g).1 x
  obtain ⟨_,hp,k,r⟩ := m
  have j := frob_slice hp 1
  rw [← k] at j
  obtain ⟨z,t,l,_⟩ := along_iff.mp j
  exact ⟨z,by simpa using l,x.val,x.property,⟨b.lies,hp,k,r⟩,t⟩

theorem frobenius_marked (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (k : IsFrobenius N p z) : ∃ b : Branch, b.p = p ∧ Marked α γ b z := by
  obtain ⟨t,x,m,n⟩ := (frobenius_iff_step a h).mp k
  have A := all_points a h p
  obtain ⟨f,g,_⟩ := A.2.2.2.1
  have l := (A.2.2.2.2 f g).1 ⟨x,m⟩
  exact ⟨⟨p,_,l.1⟩,rfl,t,x,m,l,n⟩

end Spectrum

end ReturnComparison.Gaussian
