import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Conj

noncomputable section
namespace ReturnComparison.Gaussian
namespace WreathRigidity
open Function Set
open scoped Classical
variable {A Γ Q : Type} [Group A] [Group Γ] [Group Q] {π : Γ →* Q}
    {c : Γ → Q → ZMod 5} {f g : A →* Γ}

def spot (a x : Q) : ZMod 5 := if x = a then 1 else 0

def code (a b x : Q) : ZMod 5 := spot a x + spot a x + spot b x

theorem shift (a b t x : Q) : code a b (t⁻¹ * x) = code (t * a) (t * b) x := by
  simp only [code,spot,inv_mul_eq_iff_eq_mul]

omit [Group Q] in
theorem recover {a b y z : Q} (h : ∀ x, code a b x = code y z x) : a = y ∧ b = z := by
  have k : a = y := by
    by_contra l
    have e := h a
    simp only [code,spot,ite_true,l,ite_false] at e
    split_ifs at e <;> exact absurd e (by decide)
  subst y
  refine ⟨rfl,?_⟩
  have e := add_left_cancel (h b : (spot a b + spot a b) + spot b b = _ + spot z b)
  by_contra l
  exact (show (1 : ZMod 5) ≠ 0 by decide) (by simpa [spot,l] using e)

def Word (x y : Γ) : Γ := x * x * (y * x * y⁻¹)

theorem word_image (g : A →* Γ) (x y : A) : g (Word x y) = Word (g x) (g y) := by
  simp [Word]

theorem word_ker {x : Γ} (u : π x = 1) (y : Γ) : π (Word x y) = 1 := by
  simp [Word,u]

end WreathRigidity
end ReturnComparison.Gaussian
