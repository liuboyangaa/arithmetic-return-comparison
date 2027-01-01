import Gaussian.ReverseCharts

/-! Pullback of the exact representation and unramified tests in
LocalLanglandsTheory.Datum (all powers, all lifts). -/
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

omit [NumberField K] in
theorem rep (h : D'.IsRep ε ρ) : D.IsRep ε (ρ ∘ S.q) where
  one := by rw [Function.comp_apply,map_one,h.one]
  mul x y l r := by simp only [Function.comp_apply,map_mul,h.mul _ _ ((S.field _).mp l) ((S.field _).mp r)]
  unitary x l := h.unitary _ ((S.field _).mp l)
  cont := h.cont.comp S.q.continuous.continuousOn (fun x l => (S.field _).mp l)

theorem unr (h : D'.Unr ε ρ v a) : D.Unr ε (ρ ∘ S.q) v a := by
  intro p x τ m c l
  rw [Function.comp_apply,S.loc c l]
  exact h _ _ _ _ _ ((S.weil ..).mp l)

theorem attached (h : D'.Attached ε ρ Y) : D.Attached ε (ρ ∘ S.q) Y := by
  refine ⟨h.1,S.rep h.2.1,?_⟩
  filter_upwards [h.2.2] with w hw
  obtain ⟨b,r,u⟩ := hw
  exact ⟨b,r,S.unr u⟩

omit [NumberField K] in
theorem rep_iff : D'.IsRep ε ρ ↔ D.IsRep ε (ρ ∘ S.q) := by
  refine ⟨S.rep,fun k => ?_⟩
  simpa [Function.comp_def,symm] using S.symm.rep k

theorem unr_iff : D'.Unr ε ρ v a ↔ D.Unr ε (ρ ∘ S.q) v a := by
  refine ⟨S.unr,fun k => ?_⟩
  simpa [Function.comp_def,symm] using S.symm.unr k

theorem attached_iff : D'.Attached ε ρ Y ↔ D.Attached ε (ρ ∘ S.q) Y := by
  refine ⟨S.attached,fun k => ?_⟩
  simpa [Function.comp_def,symm] using S.symm.attached k

end Similar
end Parameters

end ReturnComparison.Gaussian
