import Gaussian.WeilRigidity
import Gaussian.SimultaneousFields
import Gaussian.RealizeDatum
import GaussianModel.Foundations.Hecke.Equidistribution

/-! The actual finite local rule in Candidate.IsQuotient restricted
to arithmetic frames. We will only use its local sets of Artin values. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}

structure Linked (F : Frames Z) (θ : Z →ₜ* W.W) : Prop where
  gal (z : Z) : W.gal (θ z) = F.π z
  local_rule (p : Nat.Primes) : W.AtPrime (F.emb p).toRingHom (θ.comp (F.adic p))

def shift (F : Frames Z) (x : Z) (i : K →+* Qb) :=
  (F.π x : Qb →+* Qb).comp i

omit [NumberField K] [IsTopologicalGroup Z] in
theorem shift_eq (l : Linked F θ) (x : Z) (i : K →+* Qb) :
    shift F x i = W.act (θ x) i := by
  unfold Candidate.act shift
  rw [l.gal]

omit [NumberField K] in
theorem lies (l : Linked F θ) (i : K →+* Qb) (z : Z) :
    θ z ∈ W.sub i ↔ F.datum.H i z := by
  rw [sub_iff,l.gal]
  rfl

theorem shift_place (r : F.datum.Weil i v p x σ (-(m : ℤ))) :
    PlaceOf ((F.emb p).toRingHom.comp (shift F x i)) v :=
  r.1

end WeilDescent
end ReturnComparison.Gaussian
