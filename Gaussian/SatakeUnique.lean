import Gaussian.RationalSources
import Mathlib.RingTheory.Polynomial.Vieta
import GaussianModel.Foundations.Hecke.Characters

/-! Uniqueness at an individual place from the original Hecke
eigenvalue formula, with no Ramanujan or global uniqueness law. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

open RamanujanSelberg Polynomial
variable {v : Pl K} {a b : Multiset ℂ}

theorem parameter_ext {n : ℕ} (m : a.card = n) (l : b.card = n)
    (d : ∀ j ≤ n, a.esymm j = b.esymm j) : a = b := by
  have h : (a.map fun t => X - C t).prod = (b.map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,m,l]
    refine Finset.sum_congr rfl fun j k => ?_
    rw [d j (Nat.lt_succ_iff.mp (Finset.mem_range.mp k))]
  have t := congrArg Polynomial.roots h
  rwa [roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at t

theorem sat_unique (f : RamanujanSelberg.Form K) (m : Sat v f.φ a) (l : Sat v f.φ b) : a = b := by
  obtain ⟨π,t⟩ := HeckeCharacters₂.exists_uniformizer v
  obtain ⟨g,r⟩ := Function.ne_iff.mp f.cusp.ne
  have z : f.φ g ≠ 0 := r
  have c : (0 : ℝ) < q v := by
    have j := Ideles.one_lt_pnorm v
    change (0 : ℝ) < (Ideles.pnorm v : ℝ)
    exact_mod_cast (zero_lt_one.trans j)
  refine parameter_ext m.1 l.1 fun k e => ?_
  have u := (m.2.2 π t k e g).symm.trans (l.2.2 π t k e g)
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 c).ne'))
    (mul_right_cancel₀ z u)

theorem isobaric_unique {Y : RealIsobaricSum K}
    (m : Y.HasIsobaricSatakeParameters v a) (l : Y.HasIsobaricSatakeParameters v b) : a = b := by
  obtain ⟨a,j,rfl⟩ := m
  obtain ⟨b,k,rfl⟩ := l
  have e : a = b := funext fun t => sat_unique _ (j t) (k t)
  rw [e]

end WeilDescent
end ReturnComparison.Gaussian
