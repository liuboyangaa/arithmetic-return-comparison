import Gaussian.JointErrors
import Gaussian.MixedCompact
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace ReturnComparison.Gaussian
namespace JointDiagrams
open Function Set Filter MixedMoments
open scoped Classical
variable {A B J Z : Type} {I U : Type*} [Group A] [Group B] {π : A → Z} {ρ : B → Z}
    {p : J → A → ℂ} {q : J → B → ℂ} {x : I → A} {y : I → U → B}

def FiniteTest (π : A → Z) (ρ : B → Z) (p : J → A → ℂ) (q : J → B → ℂ)
    (x : I → A) (y : I → U → B) : Prop :=
  ∀ (s : Finset A) (d : Finset I) (l : Finset J) (ε : ℝ), 0 < ε →
    ∃ (f : A → B) (u : U), (∀ a ∈ s, ρ (f a) = π a) ∧
      (∀ i ∈ d, f (x i) = y i u) ∧ ∀ j ∈ l, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
        dist (p j (a * b * c⁻¹)) (q j (f a * f b * (f c)⁻¹)) ≤ ε

def AllAt (π : A → Z) (ρ : B → Z) (p : J → A → ℂ) (q : J → B → ℂ)
    (f : A → B) : Prop := (∀ a, ρ (f a) = π a) ∧ Exact p q f

def err (p : J → A → ℂ) (q : J → B → ℂ) (j : J × A × A × A) (f : A → B) :=
  error p q id f j.1 j.2.1 j.2.2.1 j.2.2.2

theorem extend (o : Surjective ρ) (v : FiniteTest π ρ p q x y)
    (d : Finset I) (b : Finset (J × A × A × A)) (r : ℝ) (h : 0 < r) :
    ∃ (f : A → B) (u : U), (∀ a, ρ (f a) = π a) ∧
      (∀ i ∈ d, f (x i) = y i u) ∧ ∀ j ∈ b, err p q j f ≤ r := by
  let s := d.image x ∪ b.image (fun i => i.2.1) ∪
    b.image (fun i => i.2.2.1) ∪ b.image (fun i => i.2.2.2)
  obtain ⟨f,u,g,i,k⟩ := v s d (b.image Prod.fst) r h
  choose t w using o
  let l (a : A) := if a ∈ s then f a else t (π a)
  have a (z) (m : z ∈ s) : l z = f z := by simp [l,m]
  refine ⟨l,u,fun z => ?_,fun j m => ?_,fun j m => ?_⟩
  · by_cases e : z ∈ s
    · rw [a _ e,g _ e]
    · simp [l,e,w]
  · have e : x j ∈ s := by
      simp only [s,Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ m)))
    rw [a _ e,i j m]
  · have e : j.2.1 ∈ s := by
      simp only [s,Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem (fun z : J × A × A × A => z.2.1) m)))
    have e' : j.2.2.1 ∈ s := by
      simp only [s,Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem (fun z : J × A × A × A => z.2.2.1) m))
    have e'' : j.2.2.2 ∈ s := Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun z : J × A × A × A => z.2.2.2) m)
    unfold err error triple
    rw [a _ e,a _ e',a _ e'']
    exact k _ (Finset.mem_image_of_mem _ m) _ e _ e' _ e''

end JointDiagrams
end ReturnComparison.Gaussian
