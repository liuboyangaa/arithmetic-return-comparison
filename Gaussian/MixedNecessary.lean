import Gaussian.MixedInclusion

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

theorem necessary [Nonempty P] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : ∀ j, Continuous (q j)) (b : Rich G) {w : A →* B}
    (k : ∀ j x, p j x = q j (w x)) : Mixed F G p q :=
  (inclusion_of_hom k).dense_target v b

end MixedMoments
end ReturnComparison.Gaussian
