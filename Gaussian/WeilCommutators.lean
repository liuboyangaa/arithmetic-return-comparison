import Gaussian.WeilBoundary

/-! A commutator computation before passage to topological closure.
No lift of a cyclic generator is required to have finite order. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}


section
open scoped commutatorElement
variable {G B : Type} [Group G] [CommGroup B] {V U : Subgroup G} {f : G → B} {t : G}
def Preserves (V : Subgroup G) (f : G → B) (t : G) :=
  ∀ x ∈ V, t * x * t⁻¹ ∈ V ∧ f (t * x * t⁻¹) = f x

omit [CommGroup B] in
theorem pres_pow (h : Preserves V f t) (n : ℕ) : Preserves V f (t ^ n) := by
  induction n with
  | zero => simp [Preserves]
  | succ n ih =>
    intro x a
    obtain ⟨m,e⟩ := ih x a
    rw [pow_succ',show t*t^n*x*(t*t^n)⁻¹ = t*(t^n*x*(t^n)⁻¹)*t⁻¹ by group,← e]
    exact h _ m

theorem commute_identity {r s : G} (h : Commute r s) (x y : G) :
    ⁅x*r,y*s⁆ = x * (r*y*r⁻¹) * (s*x⁻¹*s⁻¹) * y⁻¹ := by
  rw [commutatorElement_def,mul_assoc x r,← mul_assoc r y]
  have e : r*y*s = r*y*r⁻¹*s*r := by rw [mul_assoc _ s,h.eq.symm];group
  rw [e];group

theorem cyclic_comms
    (d : ∀ u ∈ U, ∃ x ∈ V, ∃ n : ℕ, u = x*t^n)
    (m : ∀ a ∈ V, ∀ b ∈ V, f (a*b) = f a*f b)
    (h : Preserves V f t) (u : G) (a : u ∈ U) (v : G) (b : v ∈ U) :
    ⁅u,v⁆ ∈ V ∧ f ⁅u,v⁆ = 1 := by
  obtain ⟨x,hx,n,rfl⟩ := d u a
  obtain ⟨y,hy,k,rfl⟩ := d v b
  have one : f 1 = 1 := by simpa using (m 1 (one_mem _) 1 (one_mem _)).symm
  obtain ⟨i,r⟩ := pres_pow h n _ hy
  obtain ⟨j,s⟩ := pres_pow h k _ (inv_mem hx)
  rw [commute_identity ((Commute.refl t).pow_pow n k)]
  refine ⟨mul_mem (mul_mem (mul_mem hx i) j) (inv_mem hy),?_⟩
  rw [m _ (mul_mem (mul_mem hx i) j) _ (inv_mem hy),m _ (mul_mem hx i) _ j,m _ hx _ i,
    r,s,mul_right_comm (f x),← m _ hx _ (inv_mem hx),mul_inv_cancel,one,one_mul,
    ← m _ hy _ (inv_mem hy),mul_inv_cancel,one]

end
end WeilDescent
end ReturnComparison.Gaussian
