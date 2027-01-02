import Gaussian.IntegerModels

/-! All simple bounds, including signed ones and the infinite place.
The original volume only sees degree distance zero. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives.BaseExistence₄ GaussianFoundations.Large
variable [Sheaves L] [Places L] {σ : GalQ}

theorem marked_sizes (h : SameReadings A B σ)
    {u v : AlgebraicPrime → ℝ} (s : AlgebraicPrime.Simple u)
    (t : AlgebraicPrime.Simple v) (e : ∀ w, u w = v (σ • w)) :
    Same (A.div u) (B.div v) := by
  have pos {p q : AlgebraicPrime → ℝ} (i : AlgebraicPrime.Simple p)
      (j : AlgebraicPrime.Simple q) (z : ∀ w, p w = q (σ • w)) :
      Same (A.div p ⊔ 0) (B.div q ⊔ 0) := by
    rw [← div_pos A i,← div_pos B j]
    exact (same_iff (A.div_nonneg (simple_pos i) le_sup_right)
      (B.div_nonneg (simple_pos j) le_sup_right)).mpr
      (readings_order h (simple_pos i) (simple_pos j) le_sup_right le_sup_right
        (fun w => by simp [z w]))
  have neg {p : AlgebraicPrime → ℝ} (i : AlgebraicPrime.Simple p) :
      AlgebraicPrime.Simple (-p) := by
    obtain ⟨S,f⟩ := i.supp
    exact ⟨i.loc.map (fun x => -x),S,fun v a => by simp [f v a]⟩
  have minus (D : L.Div) : (-1 : ℝ) • D = -D := by ext; simp
  have dn (C : Zones L) {p : AlgebraicPrime → ℝ} (i : AlgebraicPrime.Simple p) :
      C.div (-p) = -C.div p := by
    simpa only [neg_smul,one_smul,minus] using C.div_smul (-1 : ℝ) i
  have n := pos (neg s) (neg t) (fun w => congrArg Neg.neg (e w))
  rw [dn A s,dn B t] at n
  have k := (pos s t e).add (n.smul (-1))
  have l (D : L.Div) : D ⊔ 0 + -((-D) ⊔ 0) = D := by
    rw [← sub_eq_add_neg]
    exact posPart_sub_negPart D
  simpa only [minus,l] using k

end ScalarActions
end ReturnComparison.Gaussian
