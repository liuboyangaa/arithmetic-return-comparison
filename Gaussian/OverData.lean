import Gaussian.CanonicalDatum

/-! Varying all finite embeddings and the archimedean representative
simultaneously. The objects whose uniqueness we prove are original
Datum values, not a quotient of them. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
open ReturnComparison.Gaussian.Parameters ShtukaTheory

variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {F : Frames Z} {B : Frames Y}

variable {F' : Frames Z}
open Parameters

def OverData (F : Frames Z) (D : Datum) : Prop :=
  ∃ B : Frames Z, B.π = F.π ∧ B.adic = F.adic ∧ B.real = F.real ∧ B.datum = D

def Frames.setArch (F : Frames Z) (e : Qb →+* ℂ)
    (l : ∀ a, e (F.datum.gal F.datum.j a) = conj (e a)) :
    Frames Z := {F with e, conjAt := l}

theorem over_iff {D : Datum} :
    OverData F D ↔ ∃ (e : Qb →+* ℂ) (k : ∀ a, e (F.datum.gal F.datum.j a) = conj (e a)),
      orient F.datum e k = D := by
  constructor
  · rintro ⟨T,h,u,v,rfl⟩
    have k (a) : T.e (F.datum.gal F.datum.j a) = conj (T.e a) := by
      change T.e (F.π (F.real jReal) a) = _
      rw [← h,← v,T.conjAt]
    exact ⟨T.e,k,datum_eq (F := F.setArch T.e k) h.symm u.symm v.symm rfl⟩
  · rintro ⟨e,k,rfl⟩
    exact ⟨F.setArch e k,rfl,rfl,rfl,rfl⟩

theorem unique_datum (A : Relates F B) (l : B.datum.IsLanglands) :
    ∃! D : Datum, OverData F D ∧ D.IsLanglands := by
  obtain ⟨e,⟨k,h⟩,m⟩ := A.similar.unique_orientation l
  refine ⟨orient F.datum e k,⟨over_iff.mpr ⟨e,k,rfl⟩,h⟩,?_⟩
  rintro D ⟨p,r⟩
  obtain ⟨f,t,rfl⟩ := over_iff.mp p
  have eq := m f ⟨t,r⟩
  subst f
  rfl

end Realization
end ReturnComparison.Gaussian
