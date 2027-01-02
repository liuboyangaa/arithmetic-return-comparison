import Gaussian.CancelDivision

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}

/-- The index starts at one copy. -/
def copies (U : C) : ℕ → C
  | 0 => U
  | n+1 => U ⊞ copies U n

theorem count {r : C → ℝ} (a : Arithmetic.Additive r) (n : ℕ) :
    r (copies U n) = ((n:ℝ)+1) * r U := by
  induction n with
  | zero => simp [copies]
  | succ n d =>
    rw [copies,plus a,d,Nat.cast_succ,add_mul ((n:ℝ)+1) 1,one_mul,add_comm]

theorem combine {f : X ⟶ U ⊞ V} {g : U ⊞ V ⟶ Y}
    (a : (f ≫ biprod.fst) ≫ (biprod.inl ≫ g) = 0)
    (b : (f ≫ biprod.snd) ≫ (biprod.inr ≫ g) = 0) : f ≫ g = 0 := by
  have q := congrArg (fun h => f ≫ h ≫ g) (biprod.total (X := U) (Y := V))
  simp only [Category.assoc] at a b
  simpa only [add_comp,comp_add,Category.assoc,Category.id_comp,a,b,add_zero] using q.symm

theorem other (a : Division U) (b : Division V)
    (p : ¬ Nonempty (U ≅ V)) (n : ℕ) (f : U ⟶ copies V n) (g : copies V n ⟶ U) :
    f ≫ g = 0 := by
  induction n with
  | zero => exact through a b p f g
  | succ n d =>
    rw [copies] at f g
    exact combine (through a b p _ _) (d _ _)

theorem through_many (a : Division U) (b : Division V)
    (p : ¬ Nonempty (U ≅ V)) (m n : ℕ)
    (f : copies U m ⟶ copies V n) (g : copies V n ⟶ copies U m) : f ≫ g = 0 := by
  suffices h : ∀ (k l : ℕ) (x : copies U k ⟶ copies V n) (y : copies V n ⟶ copies U l),
      x ≫ y = 0 from h m m f g
  have j : ∀ (l : ℕ) (x : U ⟶ copies V n) (y : copies V n ⟶ copies U l), x ≫ y = 0 := by
    intro l x y
    induction l with
    | zero => exact other a b p n _ _
    | succ l d =>
      revert y
      rw [copies]
      intro y
      apply biprod.hom_ext
      · rw [Category.assoc,other a b p n _ _,zero_comp]
      · rw [Category.assoc,d,zero_comp]
  intro k l x y
  induction k with
  | zero => exact j l _ _
  | succ k d =>
    revert x
    rw [copies]
    intro x
    apply biprod.hom_ext'
    · rw [← Category.assoc,j l,comp_zero]
    · rw [← Category.assoc,d,comp_zero]

theorem cancel_copies (a : Division U) (n : ℕ)
    (e : copies U n ⊞ X ≅ copies U n ⊞ Y) : Nonempty (X ≅ Y) := by
  induction n with
  | zero => exact cut a e
  | succ n d =>
    rw [copies] at e
    exact d (cut a ((biprod.associator _ _ _).symm ≪≫ e ≪≫ biprod.associator _ _ _)).some

end Rigid
end ReturnComparison.Gaussian
