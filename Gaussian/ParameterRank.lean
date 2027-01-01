import Gaussian.RationalTests

/-! Degree zero really samples the identity. Rank preservation
does not require the Satake parameters to be normalized in advance. -/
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

open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove exists_pnorm_eq_pow)
variable {χ : positive (fieldGroup D ε)} {ψ : positive (fieldGroup D' ε)}

theorem degree_zero (P : Ideal (𝓞 Qb)) (q : ℕ) : Deg P q 1 0 :=
  ⟨0,0,by simp,fun _ => by simp⟩

theorem loc_id (D : Datum) (p : Nat.Primes) (x : D.Z) :
    D.loc p x 1 1 = 1 := by
  have e := D.w_mul p _ _ _ _ (degree_zero _ _) (degree_zero _ _)
  rw [mul_one] at e
  have u := mul_eq_left.mp e.symm
  simp [Datum.loc,u]

theorem rank_agrees (h : recording D ε χ = recording D' ε ψ) :
    χ.val 1 = ψ.val 1 := by
  obtain ⟨p,r⟩ := (recordings_eq.mp h).exists
  obtain ⟨v,m⟩ := exists_below ε (D.max p).1 (D.max p).2
  let s : Test ε :=
    ⟨v,p,D.P p,(D.max p).1,(D.max p).2,m,1,fun _ => rfl,0,degree_zero _ _,1⟩
  have l (A : Datum) : s.value A = 1 :=
    Subtype.ext (loc_id A p (s.choice A))
  simpa only [l] using r s rfl

theorem dimension {ρ : D.Z → Mat n} {τ : D'.Z → Mat m}
    (r : D.IsRep ε ρ) (t : D'.IsRep ε τ) {e : Matching D D' ε} (h : Preserves e)
    (g : e (of_matrices r) = of_matrices t) : n = m := by
  have b := h (of_matrices r)
  rw [g] at b
  have u := rank_agrees b.symm
  change (ρ 1).trace = (τ 1).trace at u
  simpa [r.one,t.one] using u

end Parameters

end ReturnComparison.Gaussian
