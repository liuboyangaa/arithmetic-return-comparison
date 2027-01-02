import Gaussian.ScalarSylvester

noncomputable section
namespace ReturnComparison.Gaussian
namespace Sylvester
open Polynomial
variable {R S I : Type*} [CommRing R] [Ring S] (f g : R →+* S) (x : R) (a : I → R)

def packet (s : Finset I) : R[X] := ∏ i ∈ s, (X - C (a i))

theorem extract (s : Finset I) (u : S) (n : u ≠ 0)
    (h : action f g x (packet a s) u = 0) :
    ∃ i ∈ s, ∃ v : S, v ≠ 0 ∧ f (a i) * v = v * g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packet,n] at h
  | @insert i s hi ih =>
    have k : packet a (insert i s) = (X - C (a i)) * packet a s :=
      Finset.prod_insert hi
    rw [k,map_mul,map_sub] at h
    let w := action f g x (packet a s) u
    by_cases b : w = 0
    · obtain ⟨j,l,t,p,r⟩ := ih b
      exact ⟨j,Finset.mem_insert_of_mem l,t,p,r⟩
    have d : action f g x X = right g x := eval₂_X ..
    have e : action f g x (C (a i)) = left f (a i) := eval₂_C ..
    rw [d,e] at h
    exact ⟨i,Finset.mem_insert_self ..,w,b,(sub_eq_zero.mp
      (show w * g x - f (a i) * w = 0 from h)).symm⟩

theorem root_acts {s : Finset I} {i : I} (hi : i ∈ s) (e : a i = x)
    (u : S) (n : u ≠ 0)
    (h : ∀ j ∈ (packet a s).support,
      f ((packet a s).coeff j) * u = u * g ((packet a s).coeff j)) :
    ∃ i ∈ s, ∃ v : S, v ≠ 0 ∧ f (a i) * v = v * g x := by
  have k : (packet a s).eval x = 0 := by
    rw [packet,eval_prod]
    exact Finset.prod_eq_zero hi (by simp [e])
  apply extract f g x a s u n
  rw [transfer f g x _ u h,k,map_zero,mul_zero]

end Sylvester
end ReturnComparison.Gaussian
