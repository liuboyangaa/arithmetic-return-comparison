import Gaussian.HullBundles

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable [BraidedCategory A] {r : A → ℝ} (g : FlatRules r)

include g in
theorem mul {X' Y' : A} (x : torsionFree r X) (y : torsionFree r Y)
    (i : Occurs X X') (j : Occurs Y Y') : Occurs (X ⊗ Y) (X' ⊗ Y') := by
  obtain ⟨V,a,p,m,e⟩ := i
  obtain ⟨W,b,q,n,t⟩ := j
  have := g.flat (subbundle y b)
  have := g.flat x
  have := g.right W
  have := g.right X'
  have : Mono (a ▷ W) := (tensorRight W).map_mono a
  have : Mono (b ▷ X) := (tensorRight X).map_mono b
  have : Mono (X ◁ b) := mono_of_mono_fac (BraidedCategory.braiding_naturality_right X b)
  have : Epi (p ▷ W) := (tensorRight W).map_epi p
  have : Epi (q ▷ X') := (tensorRight X').map_epi q
  have : Epi (X' ◁ q) := epi_of_epi_fac (BraidedCategory.braiding_naturality_left q X').symm
  exact ⟨V ⊗ W,(a ▷ W) ≫ (X ◁ b),(p ▷ W) ≫ (X' ◁ q),inferInstance,inferInstance⟩

variable (U : ℕ → A) (b : ∀ n, torsionFree r (U n))

include g b in
theorem monoidal : (hull U).IsMonoidal where
  prop_unit := word U .unit
  prop_tensor X Y x y := by
    obtain ⟨i,h⟩ := x
    obtain ⟨j,k⟩ := y
    exact ⟨.prod i j,mul g (eval_bundle g U b i) (eval_bundle g U b j) h k⟩

end Window
end ReturnComparison.Gaussian
