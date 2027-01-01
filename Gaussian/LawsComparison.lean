import Gaussian.Correspondence

/-! The common image, and hence the semiring equivalence, follows
from the separate source correspondences. No relation between D and
D' is part of the hypotheses. -/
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

theorem recording_injective (h : Correspondence D ε) :
    Function.Injective (recording D ε) := by
  intro χ ψ e
  obtain ⟨_,ρ,r,rfl⟩ := matrix_form χ
  obtain ⟨_,τ,t,rfl⟩ := matrix_form ψ
  obtain ⟨a,_,l⟩ := h.forms _ _ r
  have w := (spherical_iff h t).mpr (e.symm.trans (reads_unr r l))
  have u := h.separation _ _ _ _ r t a l w
  exact Subtype.ext (funext fun z => u z z.property)

def automorphicValues (ε : K →+* Qb) : Set (Values ε) :=
  {y | ∃ a, Occurs a ∧ moments ε a = y}

theorem recording_image (h : Correspondence D ε) :
    ((recording D ε).rangeS : Set (Values ε)) = automorphicValues ε := by
  ext y
  constructor
  · rintro ⟨χ,rfl⟩
    obtain ⟨_,ρ,r,rfl⟩ := matrix_form χ
    obtain ⟨a,b,l⟩ := h.forms _ _ r
    exact ⟨a,b,(reads_unr r l).symm⟩
  · rintro ⟨a,b,rfl⟩
    obtain ⟨_,ρ,r,l⟩ := h.parameters a b
    exact ⟨of_matrices r,reads_unr r l⟩

abbrev Matching (D D' : Datum) (ε : K →+* Qb) :=
  positive (fieldGroup D ε) ≃+* positive (fieldGroup D' ε)

def Preserves (e : Matching D D' ε) : Prop :=
  ∀ χ, recording D' ε (e χ) = recording D ε χ

theorem unique_comparison (h : Correspondence D ε) (k : Correspondence D' ε) :
    ∃! e : Matching D D' ε, Preserves e :=
  observation_unique (recording_injective h) (recording_injective k)
    ((recording_image h).trans (recording_image k).symm)

theorem comparison_of_laws (h : D.Laws ε) (k : D'.Laws ε) :
    ∃! e : Matching D D' ε, Preserves e :=
  unique_comparison (of_laws h) (of_laws k)

theorem shared_parameters (h : Correspondence D ε) (k : Correspondence D' ε)
    {ρ : D.Z → Mat n} {τ : D'.Z → Mat m} (r : D.IsRep ε ρ) (s : D'.IsRep ε τ)
    {e : Matching D D' ε} (w : Preserves e) :
    e (of_matrices r) = of_matrices s ↔
      ∃ a, Occurs a ∧ Spherical D ε ρ a ∧ Spherical D' ε τ a := by
  constructor
  · intro l
    obtain ⟨a,b,u⟩ := h.forms _ _ r
    exact ⟨a,b,u,(spherical_iff k s).mpr (by rw [← l,w _]; exact reads_unr r u)⟩
  · rintro ⟨a,_,p,q⟩
    exact recording_injective k ((w _).trans ((reads_unr r p).trans (reads_unr s q).symm))

end Parameters

end ReturnComparison.Gaussian
