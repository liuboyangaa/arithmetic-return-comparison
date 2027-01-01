import Gaussian.FirstPlace

/-! Compare the full set of rational test traces with Frobenius
power traces. Uniformity includes every choice in the raw local map. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations Function NumberField LocalLanglandsTheory
open Parameters Filter
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {p : Nat.Primes} {σ : GQ} {x : A} {y : B} {f : A → ℂ} {g : B → ℂ}

open ModelCorollaries.Statement (Rep)
open RamanujanSelberg (Pl)
variable {d : ℕ}

def table (S : Parameters.Clock D A) (f : A → ℂ) : Values baseQ :=
  ↑(fun s : Test baseQ => f (compactPart S (s.value D).1))

def tables (S : Parameters.Clock D A) : Set (Values baseQ) :=
  {a | ∃ f, IsUnitaryRepCharacter f ∧ table S f = a}

def fromCompact (ρ : Rep A d) (z : D.Z) : LocalLanglandsTheory.Mat d :=
  (ρ (compactPart S z)).val

theorem from_compact_rep (ρ : Rep A d) : D.IsRep baseQ (fromCompact S ρ) := by
  refine ⟨?_,fun g h _ _ => ?_,fun g _ => (ρ _).property.1,?_⟩
  · simp [fromCompact]
  · simp [fromCompact]
  · exact (ρ.continuous.comp (compactPart S).continuous).subtype_val.continuousOn

theorem power_at (ρ : Rep A d) {a : Multiset ℂ}
    (h : D.Unr baseQ (fromCompact S ρ) (placeQ p) a)
    (b : S.frobenius p x) (k : ℕ) : tr ρ (x^k) = (a.map (· ^ k)).sum := by
  obtain ⟨σ,c,l,j⟩ := b
  have t := frob_weil l
  have y := h p 1 (σ^k) k (c^k) (first_powers t k)
  rw [loc_pow t,LocalLanglandsTheory.Datum.loc] at y
  simp only [map_one,inv_one,one_mul,mul_one] at y
  have m : IsConj (ρ (x^k)) (ρ (compactPart S ((D.w p σ * D.s p c)^k))) := by
    rw [map_pow (compactPart S)]
    obtain ⟨u,q⟩ := isConj_iff.mp (j.symm.pow k)
    refine isConj_iff.mpr ⟨ρ u,?_⟩
    rw [← map_inv,← map_mul,← map_mul,q]
    rfl
  exact (Parameters.Clock.tr_eq m).trans y

theorem test_at (ρ : Rep A d) {a : Multiset ℂ}
    (h : D.Unr baseQ (fromCompact S ρ) (placeQ p) a)
    (s : Test baseQ) (v : s.v = placeQ p) :
    tr ρ (compactPart S (s.value D).1) = (a.map (· ^ s.m)).sum := by
  rw [← v] at h
  exact h _ _ _ _ _ (s.weil D)

end WeilDescent

end ReturnComparison.Gaussian
