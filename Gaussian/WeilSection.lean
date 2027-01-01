import Gaussian.WeilCenter

/-! A compact conjugating element over Galois is automatically over W
when the two maps agree with the fixed projection. -/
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
open GeneralLinearForms.Unique (Isogenous componentMapKernel Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

omit [IsTopologicalGroup A] in
theorem compact_weight [CompactSpace A] (h : W.IsWeil) (π : A →ₜ* W.W) (x : A) :
    pos (W.artin (algebraMap ℚ Qb) (π x)) = 0 := by
  let j := algebraMap ℚ Qb
  let f : A →ₜ* Class ℚ := (recip h j).comp
    ⟨π.toMonoidHom.codRestrict (W.sub j) (fun a => over_rat W (π a) j),
      π.continuous.subtype_mk _⟩
  change pos (f x) = 0
  by_contra n
  have t := abs_pos.mpr n
  obtain ⟨M,b⟩ := (isCompact_range (Ideles.continuous_pos.comp f.continuous).abs).bddAbove
  obtain ⟨m,r⟩ := exists_nat_gt (M / |pos (f x)|)
  have l : |pos (f (x^m))| ≤ M := b ⟨x^m,rfl⟩
  rw [map_pow,Ideles.pos_pow,abs_mul,Nat.abs_cast] at l
  exact (not_lt.mpr l) ((div_lt_iff₀ t).mp r)

variable {D D' : LocalLanglandsTheory.Datum}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {w v : A ≃ₜ* B} {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

def sec (S : Parameters.Clock D A) : A →ₜ* D.Z :=
  ⟨S.f.symm.toMonoidHom.comp (MonoidHom.inr _ _),
    S.f.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩

omit [IsTopologicalGroup A] in
theorem sec_val (x : A) : S.f (sec S x) = (1,x) := S.f.apply_symm_apply _

end WeilDescent
end ReturnComparison.Gaussian
