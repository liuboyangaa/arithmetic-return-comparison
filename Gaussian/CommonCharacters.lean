import Gaussian.CharacterRange

/-! All finite-dimensional unitary characters in the original Labels
interface, with no compatibility choice between absolute presentations. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Integers
open LanglandsGroupTheory Filter Topology Set
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)

namespace Spectrum
variable {L : Lin} [World L] [Integers.Large L] {Θ : Theta L}
  {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  (Λ : Labels N E) {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  {X : Type} [TopologicalSpace X] [T2Space X]

variable {n m : ℕ} {ρ : Λ.group →ₜ* U n} {σ : Λ.group →ₜ* U m}
  {a b : Place E → ℂ}

open Automorphic
variable {G : Type} [Group G] [TopologicalSpace G]

variable {Y : Flow} {M : Cover Θ Y} (Δ : Labels M E)

theorem absolute_match (f : IsAbsolute N) (g : IsAbsolute M) :
    ∃! e : positive Λ.group ≃+* positive Δ.group,
      ∀ χ, record Δ (e χ) = record Λ χ :=
  observation_unique record_injective record_injective
    ((record_absolute Λ f).trans (record_absolute Δ g).symm)

variable {Λ Δ}

def eigenvalues (ρ : Λ.group →ₜ* U n) (v : Place E) :=
  (ρ (testPoint Λ v)).val.charpoly.roots

theorem spectral_value (ρ : Λ.group →ₜ* U n) :
    ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u →
      (ρ u).val.charpoly.roots = eigenvalues ρ v := by
  filter_upwards [testPoint_spec Λ,Λ.eventually_conj ρ Motives.Local.noSmall_unitary]
    with v w c u h
  obtain ⟨g,e⟩ := c _ u w h
  rw [e, map_mul, Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul,
    ← map_mul, inv_mul_cancel_left]
  rfl

theorem spectral_record (ρ : Λ.group →ₜ* U n) :
    record Λ (of_rep ρ) = germSum (eigenvalues ρ) :=
  record_iff.mpr (reads_of_spectrum (spectral_value ρ))

theorem eigenvalues_iff {τ : Δ.group →ₜ* U m} :
    record Λ (of_rep ρ) = record Δ (of_rep τ) ↔
      eigenvalues ρ =ᶠ[cofinite] eigenvalues τ := by
  rw [spectral_record,spectral_record,germSum,germSum,table_eq]
  exact represented_iff (Θ := Θ) ⟨_,_,Λ,n,ρ,spectral_value ρ⟩
    ⟨_,_,Δ,m,τ,spectral_value τ⟩

theorem match_all_primes {τ : Δ.group →ₜ* U m}
    (k : record Λ (of_rep ρ) = record Δ (of_rep τ)) :
    ∀ᶠ v in cofinite, ∀ u w, Λ.IsFrob v u → Δ.IsFrob v w →
      (ρ u).val.charpoly.roots = (τ w).val.charpoly.roots := by
  filter_upwards [eigenvalues_iff.mp k,spectral_value ρ,spectral_value τ]
    with v e h t u w x y
  exact (h u x).trans (e.trans (t w y).symm)

theorem match_dimension {τ : Δ.group →ₜ* U m}
    (k : record Λ (of_rep ρ) = record Δ (of_rep τ)) : n = m := by
  obtain ⟨v,e⟩ := (eigenvalues_iff.mp k).exists
  simpa [eigenvalues, IsAlgClosed.card_roots_eq_natDegree] using congrArg Multiset.card e

theorem match_rank {χ : positive Λ.group} {ψ : positive Δ.group}
    (h : record Λ χ = record Δ ψ) : χ.val 1 = ψ.val 1 := by
  obtain ⟨_,ρ,rfl⟩ := exists_rep χ
  obtain ⟨_,τ,rfl⟩ := exists_rep ψ
  change tr (ρ 1) = tr (τ 1)
  simp [tr,match_dimension h]

end Spectrum

end ReturnComparison.Gaussian
