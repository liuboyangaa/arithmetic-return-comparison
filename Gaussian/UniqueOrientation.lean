import Gaussian.TwoOrientations

/-! Existence and uniqueness of the correct orientation once a single
solution exists. The other marking has identical local homomorphisms. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

  {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K} {a : Multiset ℂ}

open ShtukaTheory

def orient (D : Datum) (f : Qb →+* ℂ) (h : ∀ x, f (D.gal D.j x) = conj (f x)) :
    Datum := {D with e := f, j_gal := h}

namespace Similar
variable (S : Similar D D')

def target : Qb →+* ℂ := D'.e.comp (D'.gal S.b).toAlgHom.toRingHom

theorem target_law (x : Qb) : S.target (D.gal D.j x) = conj (S.target x) := by
  have a := congrArg D'.gal S.real
  rw [map_mul,map_mul,S.lies] at a
  change D'.e ((D'.gal S.b * D.gal D.j) x) = conj (D'.e (D'.gal S.b x))
  rw [a]
  exact D'.j_gal _

def withOrientation {f : Qb →+* ℂ} (k : ∀ x, f (D.gal D.j x) = conj (f x)) :
    Similar (orient D f k) D' where
  q := S.q
  lies := S.lies
  r := S.r
  prime := S.prime
  loc c _ w := S.loc c w
  b := S.b
  line := S.line
  real := S.real

theorem correct (l : D'.IsLanglands) {f : Qb →+* ℂ}
    (k : ∀ x, f (D.gal D.j x) = conj (f x)) :
    (orient D f k).IsLanglands ↔ f = S.target :=
  by
    rw [(S.withOrientation k).exact_criterion l]
    exact ⟨fun u => DFunLike.ext _ _ u,fun m t => DFunLike.congr_fun m t⟩

include S in
theorem unique_orientation (l : D'.IsLanglands) :
    ∃! f : Qb →+* ℂ, ∃ k, (orient D f k).IsLanglands := by
  refine ⟨S.target,⟨S.target_law,(S.correct l _).mpr rfl⟩,?_⟩
  rintro f ⟨k,h⟩
  exact (S.correct l k).mp h

end Similar
end Parameters

end ReturnComparison.Gaussian
