import Comparison
import Mathlib.Data.Fin.VecNotation

/-! Finite countermodels for selected forgetful operations.
None is asserted to satisfy either complete arithmetic theory. -/

set_option autoImplicit false
namespace ReturnComparison
namespace LocalExample

abbrev V := Bool × Bool
abbrev Ω := Fin 6
def plus (u v : V) : V := (xor u.1 v.1, xor u.2 v.2)

/-- Regular orbit and two fixed points. -/
def L : V → Ω → Ω
  | (false,false) => id
  | (true,false) => ![1,0,3,2,4,5]
  | (false,true) => ![2,3,0,1,4,5]
  | (true,true) => ![3,2,1,0,4,5]

/-- Three orbits of length two with the three different index-two kernels. -/
def R : V → Ω → Ω
  | (false,false) => id
  | (true,false) => ![1,0,2,3,5,4]
  | (false,true) => ![0,1,3,2,5,4]
  | (true,true) => ![1,0,3,2,4,5]

def p : V → Ω → Ω
  | (false,false) => id
  | (true,false) => ![0,1,4,5,2,3]
  | (false,true) => ![2,4,3,5,0,1]
  | (true,true) => ![0,2,3,1,4,5]

theorem actions :
    (∀ u v x, L (plus u v) x = L u (L v x) ∧ R (plus u v) x = R u (R v x)) ∧
    (∀ x, L (false,false) x = x ∧ R (false,false) x = x) ∧
    (∀ u v, ((∀ x, L u x = L v x) → u = v) ∧ ((∀ x, R u x = R v x) → u = v)) := by
  decide

theorem separate : ∀ u, ∃ e : Ω ≃ Ω, ∀ x, e (L u x) = R u (e x) := by
  have i : ∀ u x y, p u x = p u y → x = y := by decide
  have h : ∀ u x, p u (L u x) = R u (p u x) := by decide
  intro u
  exact ⟨Equiv.ofBijective (p u) (Finite.injective_iff_bijective.mp (fun {_ _} => i u _ _)), h u⟩

/-- Even relabelling the entire source by a bijection cannot work. -/
theorem no_joint (a : V ≃ V) :
    ¬ ∃ e : Ω ≃ Ω, ∀ u x, e (L u x) = R (a u) (e x) := by
  rintro ⟨e, h⟩
  have left : ∀ u, L u 4 = 4 := by decide
  have right : ∀ x, ¬ ∀ u, R u x = x := by decide
  apply right (e 4)
  intro u
  obtain ⟨v, rfl⟩ := a.surjective u
  rw [← h, left]

end LocalExample

section Hidden
variable {P K : Type} [Group P] [Group K]

/-- The left action on P through the first projection has exactly the
same visible labels as the regular action. -/
theorem invisible_factor (x y : P) :
    {g : P | ∃ h : P × K, h.1 = g ∧ h.1 * x = y} = {g : P | g * x = y} := by
  ext g
  exact ⟨fun ⟨h, a, b⟩ => a ▸ b, fun b => ⟨(g,1),rfl,b⟩⟩

theorem hidden_isotropy [Nontrivial K] (x y : P) :
    ¬ Nonempty ({g : P // g * x = x} ≃ {h : P × K // h.1 * y = y}) := by
  rintro ⟨e⟩
  obtain ⟨k,hk⟩ := exists_ne (1 : K)
  let a : {h : P × K // h.1 * y = y} := ⟨(1,k), one_mul _⟩
  let b : {h : P × K // h.1 * y = y} := ⟨(1,1), one_mul _⟩
  have h : e.symm a = e.symm b := Subtype.ext
    (mul_right_cancel ((e.symm a).property.trans (e.symm b).property.symm))
  exact hk (congrArg (fun z => z.val.2) (e.symm.injective h))

end Hidden
end ReturnComparison
