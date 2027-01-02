import Gaussian.JointTests

noncomputable section
namespace ReturnComparison.Gaussian
namespace JointDiagrams
open Function Set Filter MixedMoments
open scoped Classical
variable {A B J Z : Type} {I U : Type*} [Group A] [Group B] {π : A → Z} {ρ : B → Z}
    {p : J → A → ℂ} {q : J → B → ℂ} {x : I → A} {y : I → U → B}

variable [TopologicalSpace B] [IsTopologicalGroup B]

theorem err_continuous (c : ∀ j, Continuous (q j)) (z : J × A × A × A) :
    Continuous (err p q z) := by
  unfold err error triple
  exact continuous_const.dist ((c _).comp (by fun_prop))

omit [Group A] [Group B] [IsTopologicalGroup B] in
theorem compact_section (k : ∀ z, IsCompact {b | ρ b = z}) :
    IsCompact {f : A → B | ∀ a, ρ (f a) = π a} :=
  isCompact_pi_infinite (s := fun a => {b | ρ b = π a}) fun a => k (π a)

theorem limit [T2Space B] [TopologicalSpace U] [CompactSpace U]
    (k : ∀ z, IsCompact {b | ρ b = z}) (o : Surjective ρ)
    (v : ∀ j, Continuous (q j)) (l : ∀ i, Continuous (y i))
    (h : FiniteTest π ρ p q x y) :
    ∃ (f : A → B) (u : U), AllAt π ρ p q f ∧ ∀ i, f (x i) = y i u := by
  let C (i : I) := {z : (A → B) × U | z.1 (x i) = y i z.2}
  have c (i) : IsClosed (C i) :=
    isClosed_eq ((continuous_apply (x i)).comp continuous_fst) ((l i).comp continuous_snd)
  let E (j) (z : (A → B) × U) := err p q j z.1
  have u (j) : Continuous (E j) := (err_continuous v _).comp continuous_fst
  have s := (compact_section (π := π) k).prod (isCompact_univ (X := U))
  obtain ⟨⟨f,t⟩,b,m,g⟩ := closed_errors s C c E u (by
    intro d w r a
    obtain ⟨f,t,b,m,j⟩ := extend o h d w r a
    exact ⟨(f,t),⟨b,mem_univ t⟩,m,j⟩)
  refine ⟨f,t,⟨b.1,fun j a d e => ?_⟩,m⟩
  exact eq_of_dist_eq_zero (le_antisymm (g (j,a,d,e)) dist_nonneg)

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem finite {f : A → B} {u : U} (k : AllAt π ρ p q f)
    (l : ∀ i, f (x i) = y i u) : FiniteTest π ρ p q x y := by
  intro s d b r h
  refine ⟨f,u,fun a _ => k.1 a,fun i _ => l i,fun j _ a _ m _ t _ => ?_⟩
  rw [k.2,dist_self]
  exact h.le

end JointDiagrams
end ReturnComparison.Gaussian
