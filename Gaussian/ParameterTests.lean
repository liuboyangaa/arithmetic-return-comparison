import Gaussian.MatrixParameters

/-! The common trace table is indexed by literal tests in Datum.Unr.
In particular all powers, all branches and all SU(2) arguments occur.
Only the set of base places excluded by a germ is finite. -/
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

structure Test (ε : K →+* Qb) where
  v : Pl K
  p : Nat.Primes
  P : Ideal (𝓞 Qb)
  mx : P.IsMaximal
  lies : (p.val : 𝓞 Qb) ∈ P
  below : ∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom ε a ∈ P
  σ : GQ
  fixes : ∀ a, σ (ε a) = ε a
  m : ℕ
  degree : Deg P v.asIdeal.absNorm σ (-m)
  c : SU2

def tests (ε : K →+* Qb) : Filter (Test ε) := Filter.comap Test.v cofinite
abbrev Values (ε : K →+* Qb) := Germ (tests ε) ℂ

theorem values_eq {f g : Test ε → ℂ} :
    (f : Values ε) = g ↔ ∀ᶠ v in cofinite, ∀ s : Test ε, s.v = v → f s = g s :=
  Germ.coe_eq.trans eventually_comap

def Test.choice (D : Datum) (s : Test ε) := (prime_hit D s.p s.P s.mx s.lies).choose

theorem Test.weil (D : Datum) (s : Test ε) :
    D.Weil ε s.v s.p (s.choice D) s.σ (-s.m) := by
  rw [Datum.Weil,Test.choice,(prime_hit D s.p s.P s.mx s.lies).choose_spec]
  exact ⟨s.below,s.fixes,s.degree⟩

def Test.value (D : Datum) (s : Test ε) : fieldGroup D ε :=
  ⟨_,loc_in_field (s.weil D) s.c⟩

def of_weil (w : D.Weil ε v p x σ (-m)) (c : SU2) : Test ε :=
  ⟨v,p,D.prime p x,(prime_over D p x).1,(prime_over D p x).2,w.1,σ,w.2.1,m,w.2.2,c⟩

def recording (D : Datum) (ε : K →+* Qb) : positive (fieldGroup D ε) →+* Values ε where
  toFun χ := ↑(fun s : Test ε => χ.val (s.value D))
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def moments (ε : K →+* Qb) (a : Pl K → Multiset ℂ) : Values ε :=
  ↑(fun s : Test ε => ((a s.v).map (· ^ s.m)).sum)

theorem reads_unr {ρ : D.Z → Mat n} (h : D.IsRep ε ρ) {a : Pl K → Multiset ℂ}
    (r : ∀ᶠ v in cofinite, D.Unr ε ρ v (a v)) :
    recording D ε (of_matrices h) = moments ε a := by
  apply values_eq.mpr
  filter_upwards [r] with v k s e
  subst v
  exact k _ _ _ _ _ (s.weil D)

end Parameters

end ReturnComparison.Gaussian
