import Gaussian.PullDatum

/-! Ramification is retained: the fixed-vector projector criterion is
transported in both directions before taking traces. -/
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

namespace Similar
variable (S : Similar D D')

theorem factor {b : Multiset (ℂ × ℕ)} (h : D'.Factor ε ρ v b) :
    D.Factor ε (ρ ∘ S.q) v b := by
  refine ⟨h.1,?_⟩
  intro p x E A B k σ m c t l j
  rw [Function.comp_apply,S.loc c l]
  refine h.2 p (S.r p * S.q x) E A B ?_ σ m c t ((S.weil ..).mp l) j
  intro X
  rw [k]
  constructor
  · intro u τ w
    have a := (S.weil ..).mpr w
    rw [← S.loc 1 a]
    exact u τ a
  · intro u τ w
    rw [Function.comp_apply,S.loc 1 w]
    exact u τ ((S.weil ..).mp w)

omit [NumberField K] in
theorem signs (h : D'.Signs ε ρ a) : D.Signs ε (ρ ∘ S.q) a := by
  intro r x t s u m n
  let y (i) := S.b * S.q (x i)
  have real (z) : D.H ε (z⁻¹ * D.j * z) ↔
      D'.H ε ((S.b * S.q z)⁻¹ * D'.j * (S.b * S.q z)) := by
    rw [S.field,S.adjust D.j D'.j z S.real]
  have inv (i z) : D.H ε ((x i)⁻¹ * z) ↔ D'.H ε ((y i)⁻¹ * (S.b * S.q z)) := by
    rw [S.field,map_mul,map_inv]
    simp [y,mul_assoc]
  have all (z : D'.Z) (k : D'.H ε (z⁻¹ * D'.j * z)) : ∃! i, D'.H ε ((y i)⁻¹ * z) := by
    obtain ⟨z,rfl⟩ : ∃ v, S.b * S.q v = z := ⟨S.q.symm (S.b⁻¹ * z),by simp⟩
    obtain ⟨i,w,l⟩ := s z ((real _).mpr k)
    exact ⟨i,(inv i z).mp w,fun j v => l j ((inv j z).mpr v)⟩
  rw [← h r y (fun i => (real _).mp (t i)) all u m n]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply,S.adjust (D.j * D.ι u) (D'.j * D'.ι u) (x i) (by
    rw [map_mul,← mul_assoc,S.real,mul_assoc,S.line,mul_assoc])]

end Similar
end Parameters

end ReturnComparison.Gaussian
