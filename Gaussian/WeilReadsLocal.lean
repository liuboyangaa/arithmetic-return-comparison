import Gaussian.WeilDegreeRigid

/-! A single linked target realizes each idèle of inverse integral
norm with the corresponding cyclotomic degree. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}

variable {p : Nat.Primes} {n m d a b f : ℕ} {u v : W.W} {ζ : Qb}

open Realization
open RamanujanSelberg (Pl)
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {G : Frames Y} {ψ : Y →ₜ* W.W}

theorem reads_at_loc (l : ∀ z, W.gal (φ z) = D.gal z)
    {x : D.Z} {w : Pl K} {σ : GQ} (t : D.Weil i w p x σ (-(m : ℤ)))
    (e : w.asIdeal.absNorm = p.val ^ f) (c : SU2) :
    ReadsDegree W p (f*m) (φ (D.loc p x σ c)) := by
  let s := of_weil t c
  have j : W.gal (φ (D.loc p x σ c)) = W.gal (φ (s.value D).val) := by
    rw [l,l,projects_loc t]
    exact (projects_loc (s.weil D) s.c).symm
  intro n _ ζ a b
  have q := reads_test l s e a b
  rw [map_inv,j,← map_inv]
  exact q

theorem reads_place (h : W.IsWeil) (r : Linked G ψ)
    (s : Test i) (e : s.v.asIdeal.absNorm = s.p.val ^ f)
    {y : (s.v.adicCompletion K)ˣ} (a : ‖y.val‖ = ((pnorm s.v : ℝ)^m)⁻¹) :
    ∃ w ∈ W.sub i, (W.artin i w)⁻¹ = GeneralLinearForms.MainStatements₂.Weil2.atPlace s.v y ∧
      ReadsDegree W s.p (f*m) w := by
  have k : At s.v s.p (f*m) (GeneralLinearForms.MainStatements₂.Weil2.atPlace s.v y)⁻¹ :=
    ⟨y,inv_inv _,by rw [a,pow_mul,show pnorm s.v = s.p.val^f from e,Nat.cast_pow]⟩
  obtain ⟨σ,c,b,j⟩ := weil_of_hit h r
    ((hit_iff h r (shift_place (s.weil G.datum))).mpr k) e (s.weil G.datum).1
  exact ⟨_,(lies r _ _).mpr (loc_in_field b c),inv_eq_iff_eq_inv.mpr j,
    reads_at_loc (D := G.datum) r.gal b e c⟩

end WeilDescent
end ReturnComparison.Gaussian
