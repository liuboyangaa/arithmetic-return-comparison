import Gaussian.ExactOrientation
import Gaussian.ComplexSheets

/-! Exactly two choices at a fixed real involution. -/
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

def infinity (e : Qb →+* ℂ) : AlgebraicPrime :=
  ⟨0,(NormedField.toAbsoluteValue _).comp e.injective,Or.inl ⟨rfl,e,fun _ => rfl⟩⟩

def conjugate (e : Qb →+* ℂ) : Qb →+* ℂ := (starRingEnd ℂ).comp e

theorem conjugate_ne (e : Qb →+* ℂ) : conjugate e ≠ e := by
  intro h
  have k : ComplexAt (infinity e) 1 := ⟨rfl,e,fun _ => rfl,fun x =>
    (DFunLike.congr_fun h x).symm⟩
  exact k.nontrivial rfl

theorem either_orientation (D : Datum) (f : Qb →+* ℂ) (h : ∀ x, f (D.gal D.j x) = conj (f x)) :
    f = D.e ∨ f = conjugate D.e := by
  have a : ComplexAt (infinity D.e) (D.gal D.j) := ⟨rfl,D.e,fun _ => rfl,D.j_gal⟩
  have b : ComplexAt (infinity f) (D.gal D.j) := ⟨rfl,f,fun _ => rfl,h⟩
  have e := fixed_unique a.nontrivial ((a.stabilizer _).mpr (.inr rfl))
    ((b.stabilizer _).mpr (.inr rfl))
  have m : InfinitePlace.mk D.e = InfinitePlace.mk f :=
    DFunLike.ext _ _ fun x => congrArg (fun v : AlgebraicPrime => v.abs x) e
  rcases InfinitePlace.mk_eq_iff.mp m with n|n
  · exact .inl n.symm
  · exact .inr n.symm

end Parameters

end ReturnComparison.Gaussian
