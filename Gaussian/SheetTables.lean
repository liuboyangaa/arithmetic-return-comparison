import Gaussian.OpenTests

/-! Simultaneous comparison of all returns on a finite list of sheets
of the extension L. The sheet maps and all cycle lengths can vary with
the Galois element. -/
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

variable {L : Type} [Field L] [NumberField L] {η : L →+* Qb} {ι : K →+* L}

variable {u : positive (fieldGroup D η)} {u' : positive (fieldGroup D' η)}
  {I : Type} [Finite I]

def shifted (d : GQ) (η : L →+* Qb) : L →+* Qb :=
  (d⁻¹ : GQ).toRingEquiv.toRingHom.comp η

omit [NumberField L] in
theorem unshift (d : GQ) (η : L →+* Qb) (a : L) :
    d ((shifted d η) a) = η a := d.apply_symm_apply _

omit [NumberField L] in
theorem shift_zero (g : D.Z) {d : GQ} (a : D.gal g = d)
    (u : positive (fieldGroup D η)) (x : D.Z) :
    extendZero (moveChars (η := shifted d η) g (fun z => by rw [a,unshift]) u) x =
      extendZero u (g * x * g⁻¹) := by
  have k : D.H η (g * x * g⁻¹) ↔ D.H (shifted d η) x := by
    simp only [Datum.H,map_mul,map_inv,a,AlgEquiv.mul_apply]
    exact forall_congr' fun z => d.toEquiv.eq_symm_apply.symm
  by_cases l : D.H (shifted d η) x
  · rw [extendZero,extendZero,dite_eq_left l,dite_eq_left (k.mpr l)]
    rfl
  · rw [extendZero,extendZero,dite_eq_right l,dite_eq_right (mt k.mp l)]

def sheetTable (u : positive (fieldGroup D η)) (g : I → D.Z) (x : D.Z) (i : I)
    (j : ℕ) : ℂ := extendZero u (g i * x ^ j * (g i)⁻¹)

theorem sheets_match (ε : K →+* Qb) (h : Correspondence D η) (k : Correspondence D' η)
    {g : I → D.Z} {g' : I → D'.Z} (a : ∀ i, D.gal (g i) = D'.gal (g' i))
    (r : recording D η u = recording D' η u') :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test ε, s.p = p →
      sheetTable u g (s.value D).val = sheetTable u' g' (s.value D').val := by
  have B (i : I) := zero_extension_match ε
    (move_eq h k (g i) (g' i) (a i) rfl (unshift _ η) r)
  filter_upwards [eventually_all.mpr B] with p b s l
  funext i j
  exact (shift_zero _ (a i) _ _).symm.trans ((b i s l j).trans (shift_zero _ rfl _ _))

end Parameters

end ReturnComparison.Gaussian
