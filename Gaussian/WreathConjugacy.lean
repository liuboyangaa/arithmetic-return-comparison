import Gaussian.WreathCode

noncomputable section
namespace ReturnComparison.Gaussian
namespace WreathRigidity
open Function Set
open scoped Classical
variable {A Γ Q : Type} [Group A] [Group Γ] [Group Q] {π : Γ →* Q}
    {c : Γ → Q → ZMod 5} {f g : A →* Γ}

structure Marker (π : Γ →* Q) (c : Γ → Q → ZMod 5) : Prop where
  add : ∀ {x}, π x = 1 → ∀ y t, c (x * y) t = c x t + c y t
  move : ∀ {x}, π x = 1 → ∀ y t, c (y * x * y⁻¹) t = c x ((π y)⁻¹ * t)
  located : ∃ x, π x = 1 ∧ c x = spot 1

theorem Marker.translate (k : Marker π c) {x : Γ} {a : Q} (b : π x = 1)
    (l : c x = spot a) (y : Γ) : c (y * x * y⁻¹) = spot (π y * a) := by
  funext z
  rw [k.move b,l]
  simp only [spot,inv_mul_eq_iff_eq_mul]

theorem Marker.word (k : Marker π c) {x : Γ} {a : Q} (b : π x = 1)
    (l : c x = spot a) (y : Γ) : c (Word x y) = code a (π y * a) := by
  funext z
  have e : π (x * x) = 1 := by rw [map_mul,b,one_mul]
  rw [Word,k.add e,k.add b,k.translate b l,l]
  rfl

theorem single_quotient (k : Marker π c) (a : Surjective f)
    (e : ∀ x, IsConj (f x) (g x)) : ∃ y : Γ, ∀ z, π (y * f z * y⁻¹) = π (g z) := by
  obtain ⟨x,b,l⟩ := k.located
  obtain ⟨u,rfl⟩ := a x
  obtain ⟨y,r⟩ := isConj_iff.mp (e u)
  have h : c (g u) = spot (π y * 1) := by rw [← r,k.translate b l]
  have j : π (g u) = 1 := by simp [← r,b]
  refine ⟨y,fun z => ?_⟩
  obtain ⟨t,m⟩ := isConj_iff.mp (e (Word u z))
  rw [word_image,word_image] at m
  have p (v) := k.move (word_ker b (f z)) t v
  simp only [m,k.word b l,k.word j h,shift,mul_one] at p
  obtain ⟨q,d⟩ := recover p
  rw [map_mul,map_mul,map_inv,q,← d,← q,mul_inv_cancel_right]

end WreathRigidity
end ReturnComparison.Gaussian
