import Gaussian.HullUniversal
import Gaussian.RelativeSystem

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable {r : A → ℝ}

omit [MonoidalCategory A] in
theorem subbundle (y : torsionFree r Y) (j : X ⟶ Y) [Mono j] : torsionFree r X :=
  fun _ i _ h => y (i ≫ j) h

omit [MonoidalCategory A] in
theorem from_torsion (a : Arithmetic.Additive r) (p : ∀ Z, 0 ≤ r Z)
    (x : r X = 0) (y : torsionFree r Y) (f : X ⟶ Y) : f = 0 := by
  have j := Serre.epi_value (factorThruImage f) a
  have q : r (image f) = 0 := by
    linarith [p (kernel (factorThruImage f)),p (image f)]
  have t := y (image.ι f) q
  have z : image.ι f = 0 := by rw [← Category.id_comp (image.ι f),t,zero_comp]
  exact (image.fac f).symm.trans (by rw [z,comp_zero])

omit [MonoidalCategory A] in
theorem sum_bundle (a : Arithmetic.Additive r) (p : ∀ Z, 0 ≤ r Z)
    (x : torsionFree r X) (y : torsionFree r Y) : torsionFree r (X ⊞ Y) := by
  intro Z i _ h
  have k : i = 0 := by
    apply biprod.hom_ext
    · rw [from_torsion a p h x (i ≫ biprod.fst),zero_comp]
    · rw [from_torsion a p h y (i ≫ biprod.snd),zero_comp]
  exact (cancel_mono i).mp (by rw [Category.id_comp,zero_comp,k])

structure FlatRules (r : A → ℝ) : Prop where
  add : Arithmetic.Additive r
  nn : ∀ X, 0 ≤ r X
  one : torsionFree r (𝟙_ A)
  product {X Y : A} : torsionFree r X → torsionFree r Y → torsionFree r (X ⊗ Y)
  flat {X : A} : torsionFree r X → (tensorRight X).PreservesMonomorphisms
  right (X : A) : (tensorRight X).PreservesEpimorphisms

variable (g : FlatRules r) (U : ℕ → A) (b : ∀ n, torsionFree r (U n))

include g b in
theorem eval_bundle (a : Word) : torsionFree r (eval U a) := by
  induction a with
  | unit => exact g.one
  | entry n => exact b n
  | sum _ _ i j => exact sum_bundle g.add g.nn i j
  | prod _ _ i j => exact g.product i j

include g b in
theorem covers : Covers (torsionFree (r ∘ (hull U).ι.obj)).ι := by
  intro X
  obtain ⟨a,W,i,p,m,e⟩ := X.property
  let Z : (hull U).FullSubcategory := ⟨W,(hull U).prop_of_mono i (word U _)⟩
  have h := subbundle (eval_bundle g U b a) i
  have z : torsionFree (r ∘ (hull U).ι.obj) Z := by
    intro V k _ t
    have := exact_limits U
    have j := h ((hull U).ι.map k) t
    apply (hull U).ι.map_injective
    rw [(hull U).ι.map_id,(hull U).ι.map_zero]
    exact j
  exact ⟨⟨Z,z⟩,ObjectProperty.homMk p,(hull U).ι.epi_of_epi_map e⟩

end Window
end ReturnComparison.Gaussian
