import Gaussian.MixedTests

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

def Inclusion (p : J → A → Y) (q : J → B → Y) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → A) (d : Finset J) (r : ℝ), 0 < r →
    ∃ y : I → B, ∀ j ∈ d, ∀ a b c, error p q x y j a b c < r

theorem Inclusion.dense_target [Nonempty P] [TopologicalSpace B] [IsTopologicalGroup B]
    (l : Inclusion p q) (v : ∀ j, Continuous (q j)) (b : Rich G) : Mixed F G p q := by
  intro I _ d r h z
  refine ⟨∅,fun x _ => ?_⟩
  let O := {y : I → B | ∀ j ∈ d, ∀ a c e, error p q x y j a c e < r}
  have u : IsOpen O := by
    simp only [O,ofPred_forall]
    refine isOpen_biInter_finset fun j _ => isOpen_iInter_of_finite fun a =>
      isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun e =>
        isOpen_lt ?_ continuous_const
    unfold error triple
    exact continuous_const.dist ((v j).comp (by fun_prop))
  obtain ⟨y,t,k⟩ := dense_iff_inter_open.mp (dense b z) O u (l I x d r h)
  exact ⟨y,k,fun j m a c e => (t j m a c e).le⟩

theorem Inclusion.pull {C D K : Type} [Group C] [Group D] {f : K → C → Y} {g : K → D → Y}
    (l : Inclusion f g) (i : A →* C) (o : D →* B) (t : J → K)
    (u : ∀ j x, p j x = f (t j) (i x)) (v : ∀ j y, q j (o y) = g (t j) y) : Inclusion p q := by
  intro I _ x d r h
  obtain ⟨y,k⟩ := l I (i ∘ x) (d.image t) r h
  refine ⟨o ∘ y,fun j m a b c => ?_⟩
  have z := k _ (Finset.mem_image_of_mem t m) a b c
  unfold error triple
  simp only [comp_apply,← map_inv,← map_mul,u,v]
  simpa only [error,triple,comp_apply,← map_inv,← map_mul] using z

theorem inclusion_of_hom {w : A →* B} (k : ∀ j x, p j x = q j (w x)) : Inclusion p q := by
  intro I _ x d r h
  refine ⟨w ∘ x,fun j _ a b c => ?_⟩
  simpa only [error,triple,comp_apply,k,map_mul,map_inv,dist_self] using h

end MixedMoments
end ReturnComparison.Gaussian
