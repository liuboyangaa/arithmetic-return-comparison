import Gaussian.SheetTables

/-! Transfer of cycles on a finite sheet set. This lemma applies to
arbitrary functions of the finite action and the indicated returned
traces, in particular the sum over fixed sheets and the product over
cycles. It concerns character identities, not the existence of a
representation realizing a given formula. -/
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

def CycleFormula (g : I → D.Z) (u : positive (fieldGroup D η))
    (χ : positive (fieldGroup D ε)) (F : GQ → (I → ℕ → ℂ) → ℂ) : Prop :=
  ∀ z : fieldGroup D ε, χ.val z = F (D.gal z) (sheetTable u g z)

theorem cycle_formula (h : Correspondence D η) (k : Correspondence D' η)
    {g : I → D.Z} {g' : I → D'.Z} (a : ∀ i, D.gal (g i) = D'.gal (g' i))
    (r : recording D η u = recording D' η u')
    {F : GQ → (I → ℕ → ℂ) → ℂ}
    (l : CycleFormula g u χ F) (w : CycleFormula g' u' ψ F) :
    recording D ε χ = recording D' ε ψ := by
  rw [recordings_eq]
  filter_upwards [sheets_match ε h k a r] with p b s t
  rw [l _,w _,projection,projection,b s t]

theorem galois_compatible (k : Correspondence D' ε) {e : Matching D D' ε} (r : Preserves e)
    (w : ∀ x : fieldGroup D ε, ∀ y : fieldGroup D' ε, D.gal x = D'.gal y → χ.val x = ψ.val y) :
    e χ = ψ := by
  apply recording_injective k
  rw [r _,recordings_eq]
  exact .of_forall fun _ s _ => w _ _ ((projection s D).trans (projection s D').symm)

theorem preserves_formula (h : Correspondence D η) (k : Correspondence D' η)
    (l : Correspondence D' ε) {e : Matching D D' ε} {t : Matching D D' η}
    (r : Preserves e) (w : Preserves t)
    {g : I → D.Z} {g' : I → D'.Z} (a : ∀ i, D.gal (g i) = D'.gal (g' i))
    {F : GQ → (I → ℕ → ℂ) → ℂ}
    (b : CycleFormula g u χ F) (j : CycleFormula g' (t u) ψ F) :
    e χ = ψ :=
  recording_injective l ((r _).trans (cycle_formula h k a (w u).symm b j))

theorem induction_sum (h : Correspondence D η) (k : Correspondence D' η)
    (l : Correspondence D' ε) {e : Matching D D' ε} {t : Matching D D' η}
    (r : Preserves e) (w : Preserves t) [Fintype I]
    {g : I → D.Z} {g' : I → D'.Z} (a : ∀ i, D.gal (g i) = D'.gal (g' i))
    (b : ∀ z : fieldGroup D ε, χ.val z = ∑ i, sheetTable u g z i 1)
    (j : ∀ z : fieldGroup D' ε, ψ.val z = ∑ i, sheetTable (t u) g' z i 1) :
    e χ = ψ :=
  preserves_formula h k l r w a (F := fun _ T => ∑ i, T i 1) b j

theorem induction_product (h : Correspondence D η) (k : Correspondence D' η)
    (l : Correspondence D' ε) {e : Matching D D' ε} {t : Matching D D' η}
    (r : Preserves e) (w : Preserves t)
    {g : I → D.Z} {g' : I → D'.Z} (a : ∀ i, D.gal (g i) = D'.gal (g' i))
    (cycles : GQ → Finset I) (length : GQ → I → ℕ)
    (b : ∀ z : fieldGroup D ε, χ.val z =
      ∏ i ∈ cycles (D.gal z), sheetTable u g z i (length (D.gal z) i))
    (j : ∀ z : fieldGroup D' ε, ψ.val z =
      ∏ i ∈ cycles (D'.gal z), sheetTable (t u) g' z i (length (D'.gal z) i)) :
    e χ = ψ :=
  preserves_formula h k l r w a (F := fun σ T => ∏ i ∈ cycles σ, T i (length σ i)) b j

end Parameters

end ReturnComparison.Gaussian
