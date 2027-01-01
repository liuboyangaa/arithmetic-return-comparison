import Gaussian.RawWeil

/-! A comparison uses conjugacy of actual local inputs. No assertions
about the undefined values of w off the Weil group are required. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

structure Similar (D D' : Datum) where
  q : D.Z ≃ₜ* D'.Z
  lies (x) : D'.gal (q x) = D.gal x
  r : Nat.Primes → D'.Z
  prime (p x) : D.prime p x = D'.prime p (r p * q x)
  loc {L : Type} [Field L] [NumberField L] {η : L →+* Qb} {w : Pl L} {p x σ} (c : SU2) {i} :
      D.Weil η w p x σ i →
      q (D.loc p x σ c) = D'.loc p (r p * q x) σ c
  b : D'.Z
  line (u) : b * q (D.ι u) = D'.ι u * b
  real : b * q D.j = D'.j * b


variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

  {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K} {a : Multiset ℂ}

namespace Similar
variable (S : Similar D D')


def Oriented (ε : K →+* Qb) : Prop := ∀ x, D.emb ε x = D'.emb ε (S.b * S.q x)

def Aligned : Prop := ∀ t, D.e t = D'.e (D'.gal S.b t)

omit [NumberField K] in
theorem oriented (h : S.Aligned) (ε : K →+* Qb) : S.Oriented ε := by
  intro x
  rw [Datum.emb,Datum.emb,map_mul,S.lies]
  exact DFunLike.ext _ _ fun _ => h _

omit [NumberField K] in
theorem field (x : D.Z) : D.H ε x ↔ D'.H ε (S.q x) := by
  rw [Datum.H,Datum.H,S.lies]

theorem weil (v : Pl K) (p : Nat.Primes) (x : D.Z) (σ : GQ) (i : ℤ) :
    D.Weil ε v p x σ i ↔ D'.Weil ε v p (S.r p * S.q x) σ i := by
  rw [Datum.Weil,Datum.Weil,S.prime]

theorem at_weil (h : D.Weil ε v p x σ i) (c : SU2) :
    S.q (D.loc p x σ c) = D'.loc p (S.r p * S.q x) σ c :=
  S.loc c h

theorem adjust (x : D.Z) (g : D'.Z) (y : D.Z) (e : S.b * S.q x = g * S.b) :
    S.q (y⁻¹ * x * y) = (S.b * S.q y)⁻¹ * g * (S.b * S.q y) := by
  have m : S.q x = S.b⁻¹ * g * S.b := by rw [mul_assoc,← e,inv_mul_cancel_left]
  rw [map_mul,map_mul,map_inv,m]
  group

end Similar
end Parameters

end ReturnComparison.Gaussian
