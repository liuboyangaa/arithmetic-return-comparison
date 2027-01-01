import Windows
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! An order isomorphism on the realized families of kernels over all
widths. It does not presuppose any identification of ambient lattices. -/

set_option autoImplicit false
namespace ReturnComparison
open Set MeasureTheory
noncomputable section

section Realised
variable {P : Type} [SemilatticeSup P] {cost : P → ℝ}
  (A B : Windows P cost) (strict : StrictMono cost)

def profileEmbedding (A : Windows P cost) (strict : StrictMono cost) :
    Pᵒᵈ ↪o (∀ k, A.X k) :=
  OrderEmbedding.ofMapLEIff (fun p k => A.mask k (OrderDual.ofDual p))
    (fun p q => (order_recovery A strict (OrderDual.ofDual q) (OrderDual.ofDual p)).symm)

abbrev Realized (A : Windows P cost) (strict : StrictMono cost) :=
  Set.range (profileEmbedding A strict)

def realize : Pᵒᵈ ≃o Realized A strict :=
  OrderEmbedding.orderIso (f := profileEmbedding A strict)

def profileIso : Realized A strict ≃o Realized B strict :=
  (realize A strict).symm.trans (realize B strict)

theorem profileIso_apply (p : Pᵒᵈ) :
    profileIso A B strict (realize A strict p) = realize B strict p := by
  simp [profileIso]

theorem profileIso_unique (e : Realized A strict ≃o Realized B strict)
    (h : ∀ p, e (realize A strict p) = realize B strict p) :
    e = profileIso A B strict := by
  ext x
  obtain ⟨p,rfl⟩ := (realize A strict).surjective x
  rw [h, profileIso_apply]

theorem profileIso_comp (C : Windows P cost) (x : Realized A strict) :
    profileIso B C strict (profileIso A B strict x) = profileIso A C strict x := by
  obtain ⟨p,rfl⟩ := (realize A strict).surjective x
  rw [profileIso_apply, profileIso_apply, profileIso_apply]

theorem profileIso_rank (x : Realized A strict) (k : ℕ) :
    B.rank k ((profileIso A B strict x).val k) = A.rank k (x.val k) := by
  obtain ⟨p,rfl⟩ := (realize A strict).surjective x
  rw [profileIso_apply]
  change B.rank k (B.mask k (OrderDual.ofDual p)) = A.rank k (A.mask k (OrderDual.ofDual p))
  rw [A.window, B.window]

theorem profileIso_meet (p q : P) (k : ℕ) :
    (profileIso A B strict (realize A strict (OrderDual.toDual (p ⊔ q)))).val k =
      B.mask k p ⊓ B.mask k q := by
  rw [profileIso_apply]
  exact B.meet k p q

end Realised

section Pullback
variable {A B C : Type} [Group A] [Group B] [Group C]

def shift (a : A) (f : A → ℝ) (x : A) := f (x*a⁻¹)
def reverseProfile (R f : A → ℝ) (x : A) := (R x)⁻¹ * f x⁻¹

theorem cylinder_shift (q : A →* B) (a : A) (f : B → ℝ) :
    shift a (f ∘ q) = (shift (q a) f) ∘ q := by
  ext x
  simp [shift]

theorem cylinder_reverse (q : A →* B) (R f : B → ℝ) :
    reverseProfile (R ∘ q) (f ∘ q) = reverseProfile R f ∘ q := by
  ext x
  simp [reverseProfile]

theorem cylinder_refine (q : A →* B) (r : B →* C) (f : C → ℝ) :
    f ∘ (r.comp q) = (f ∘ r) ∘ q := rfl

theorem cylinder_join (q : A →* B) (f g : B → ℝ) :
    (f ⊔ g) ∘ q = (f ∘ q) ⊔ (g ∘ q) := rfl

end Pullback

end
end ReturnComparison
