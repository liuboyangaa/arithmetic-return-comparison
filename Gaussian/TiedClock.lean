import Gaussian.BottomTime

/-! A compact product presentation suffices. The splitting may be
unscaled or reversed. No surjectivity assumption on the tied map. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open LocalLanglandsTheory NumberField Function Filter
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal IsFrob exists_frob frob_pow)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate atPlace)
open GaussianFoundations.Ideles
open GaussianFoundations.Motives.Fields (layer)
open GaussianFoundations
open GeneralLinearForms.Unique (Cpt)
open Parameters
open scoped Pointwise
variable {W : Candidate} {D D' : Datum} {k : Fld} [NumberField k]
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

variable {u : overField D ⊥ →* overWeil W ⊥}


variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb} {e : D.Z ≃ₜ* D'.Z}
open Realization
open RamanujanSelberg (Pl)
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {G : Frames Y} {ψ : Y →ₜ* W.W}

variable {A : Cpt} (f : D.Z ≃ₜ* Time × A)

theorem compact_modulus (g : A →ₜ* Class K) (x : A) : pos (g x) = 0 := by
  by_contra n
  have t := abs_pos.mpr n
  obtain ⟨M,b⟩ := (isCompact_range (Ideles.continuous_pos.comp g.continuous).abs).bddAbove
  obtain ⟨m,r⟩ := exists_nat_gt (M / |pos (g x)|)
  have l : |pos (g (x^m))| ≤ M := b ⟨x^m,rfl⟩
  rw [map_pow,Ideles.pos_pow,abs_mul,Nat.abs_cast] at l
  exact (not_lt.mpr l) ((div_lt_iff₀ t).mp r)

theorem tied_clock (h : W.IsWeil) (r : Linked G ψ) (t : FiniteTied D u) :
    ∃ S : Parameters.Clock D A, (∀ z, (S.f z).1.toAdd = pos (bottomWeight h (tiedMap t z))) ∧
      (∀ z, (S.f z).2 = (f z).2) ∧ S.γ = (galmap D).comp (intoCompact f) := by
  let g := (bottomWeight h).comp (tiedMap t)
  let p := g.comp (intoTime f)
  let a : ℝ →+ ℝ := AddMonoidHom.mk' (fun z => pos (p (.ofAdd z))) fun z w =>
    by rw [show Multiplicative.ofAdd (z+w) = .ofAdd z * .ofAdd w from rfl,map_mul,Ideles.pos_mul]
  have b : Continuous a := continuous_pos.comp (p.continuous.comp continuous_id)
  have e (z : D.Z) : pos (g z) = (f z).1.toAdd * a 1 := by
    conv_lhs => rw [← split_at f z,map_mul,Ideles.pos_mul]
    have v : pos (g (intoCompact f (f z).2)) = 0 := compact_modulus (g.comp (intoCompact f)) _
    rw [v,add_zero]
    change a (f z).1.toAdd = _
    simpa using map_real_smul a b (f z).1.toAdd 1
  have m : a 1 ≠ 0 := by
    obtain ⟨s,_,_,d⟩ := one_test D ⟨2,Nat.prime_two⟩
    have w := (bottom_time h r t (first_degree D s d) s.c).symm.trans (e _)
    intro j
    rw [j,mul_zero] at w
    have y : 1 < (s.p.val : ℝ) := by exact_mod_cast s.p.property.one_lt
    exact (mul_ne_zero (by norm_num : ((-1 : ℤ) : ℝ) ≠ 0) (Real.log_pos y).ne') w
  have j (z) : (reweight f (a 1) m z).1.toAdd = pos (g z) := (e z).symm
  exact ⟨⟨reweight f (a 1) m,fun _ _ _ c d => (j _).trans (bottom_time h r t d c),
    (galmap D).comp (intoCompact f),split_gal f (galmap D)⟩,j,fun _ => rfl,rfl⟩

end WeilDescent
end ReturnComparison.Gaussian
