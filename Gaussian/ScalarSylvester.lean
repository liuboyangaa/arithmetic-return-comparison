import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

/-! Transfer a polynomial identity along a single intertwiner for its coefficients.
The two representations need not commute with one another. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace Sylvester
open Polynomial
variable {R S : Type*} [CommRing R] [Ring S] (f g : R →+* S) (x : R)

def left : R →+* AddMonoid.End S where
  toFun a := AddMonoidHom.mulLeft (f a)
  map_one' := AddMonoidHom.ext fun t => (congrArg (· * t) f.map_one).trans (one_mul t)
  map_zero' := AddMonoidHom.ext fun t => (congrArg (· * t) f.map_zero).trans (zero_mul t)
  map_mul' a b := AddMonoidHom.ext fun t =>
    (congrArg (· * t) (f.map_mul a b)).trans (mul_assoc _ _ _)
  map_add' a b := AddMonoidHom.ext fun t =>
    (congrArg (· * t) (f.map_add a b)).trans (add_mul _ _ _)

def right : AddMonoid.End S := AddMonoidHom.mulRight (g x)

def action : R[X] →+* AddMonoid.End S :=
  eval₂RingHom' (left f) (right g x) fun a =>
    AddMonoidHom.ext fun t => (mul_assoc (f a) t (g x)).symm

theorem pow_right (n : ℕ) (u : S) :
    (right g x ^ n) u = u * g (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ]
    change (right g x ^ n) u * g x = _
    rw [ih,map_mul,mul_assoc]

theorem transfer (P : R[X]) (u : S)
    (h : ∀ i ∈ P.support, f (P.coeff i) * u = u * g (P.coeff i)) :
    action f g x P u = u * g (P.eval x) := by
  let ev : AddMonoid.End S →+ S := ⟨⟨fun z => z u,rfl⟩,fun _ _ => rfl⟩
  change ev (P.eval₂ (left f) (right g x)) = _
  rw [eval₂_eq_sum,eval_eq_sum]
  simp only [Polynomial.sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change f (P.coeff i) * ((right g x ^ i) u) = _
  rw [pow_right,← mul_assoc,h i hi,mul_assoc,map_mul]

end Sylvester
end ReturnComparison.Gaussian
