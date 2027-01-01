import Gaussian.LawsTransport
import Gaussian.DistinguishInfinity
import Gaussian.SeparatingForm

/-! Necessity, not just sufficiency, of the archimedean orientation.
The proof uses sep, par and inf from the stated interface. -/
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

theorem forced (l : D.Laws ε) (r : D'.Laws ε) : S.Oriented ε := by
  obtain ⟨W,z,i,u,t,m⟩ := sep_form r
  obtain ⟨ρ,h⟩ := r.par W u t
  intro x
  apply i
  apply distinguish
  intro ζ
  let v : ℂˣ := Units.mk0 (Complex.exp ζ) (Complex.exp_ne_zero ζ)
  have a := l.inf W.rank _ W (fun τ => {z τ}) (S.attached h) m x v ζ rfl
  have b := r.inf W.rank ρ W (fun τ => {z τ}) h m (S.b * S.q x) v ζ rfl
  rw [Function.comp_apply,S.adjust _ _ _ (S.line v)] at a
  simpa using a.symm.trans b

theorem criterion (h : D'.Laws ε) : D.Laws ε ↔ S.Oriented ε :=
  ⟨fun l => S.forced l h,fun a => S.laws a h⟩

end Similar
end Parameters

end ReturnComparison.Gaussian
