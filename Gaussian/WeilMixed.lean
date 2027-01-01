import Gaussian.WeilSupport

/-! A mixed rank-one comparison. The first side need only exhibit
one local class per tested place. The second uses the original
AtPrime class rule. -/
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

theorem match_supported (h : W.IsWeil) (r : Linked G ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z)
    {w : Pl K} {x : D.Z} {σ : GQ} (b : D.Weil i w p x σ (-(1 : ℤ))) (c : SU2)
    {y : (w.adicCompletion K)ˣ}
    (a : (W.artin i (φ (D.loc p x σ c)))⁻¹ = GeneralLinearForms.MainStatements₂.Weil2.atPlace w y) :
    ∃ z τ c', G.datum.Weil i w p z τ (-(1 : ℤ)) ∧
      W.artin i (ψ (G.datum.loc p z τ c')) = W.artin i (φ (D.loc p x σ c)) := by
  let t := of_weil (m := 1) b c
  have e := residue_norm b
  have g : At w p (w.asIdeal.inertiaDeg ℤ * 1) (W.artin i (φ (D.loc p x σ c))) :=
    ⟨y,a,by rw [force_norm (m := 1) h r l b c a,mul_one,pow_one,
      show pnorm w = _ from e,Nat.cast_pow]⟩
  exact ⟨_,weil_of_hit (m := 1) h r ((hit_iff h r (shift_place (t.weil G.datum))).mpr g)
    e (t.weil G.datum).1⟩

theorem mixed_rank (h : W.IsWeil) (r : Linked G ψ)
    (l : ∀ z, W.gal (φ z) = D.gal z)
    (a : Correspondence D i) (b : Correspondence G.datum i)
    (q : Supported D φ i) : RankOne D G.datum φ ψ i := by
  intro χ
  filter_upwards [q,collapse_at h l a χ,collapse_at (D := G.datum) h r.gal b χ] with w d t t' s j
  obtain ⟨p,x,σ,c,u,y,k⟩ := d s j
  obtain ⟨z,τ,c',v,m⟩ := match_supported h r l u c k
  rw [t s j p x σ c u,t' s j p z τ c' v]
  exact congrArg (fun q => (χ q : ℂ)^s.m) m.symm

end WeilDescent
end ReturnComparison.Gaussian
