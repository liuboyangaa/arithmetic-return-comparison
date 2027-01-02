import Gaussian.QuotientComparison

noncomputable section
namespace ReturnComparison.Gaussian
namespace Counted
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Rigid
universe u v u' v' u'' v''
variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C] [MonoidalCategory C] [BraidedCategory C]
  {P : A ⥤ C} (s : Relative P)
  {B : ℕ → Type u''} [∀ n, Category.{v''} (B n)] (b : ∀ n, Presented (B n))

include s b in
/-- Countably many routes, even from different source categories,
miss a common positive rank and every invertible of that rank. -/
theorem common_gap (F : ∀ n, B n ⥤ C)
    [∀ n, (F n).PreservesMonomorphisms] [∀ n, (F n).PreservesEpimorphisms] :
    ∃ t : ℝ, 0 < t ∧ (∃ X, UnitObj X ∧ s.r (P.obj X) = t) ∧
      ∀ U, UnitObj U → s.r U = t → ∀ n Y, ¬ Occurs ((F n).obj Y) U := by
  have c := Set.countable_iUnion fun n => scarce (b n) (F n) s.rank
  obtain ⟨t,k,j⟩ := misses _ c
  refine ⟨t,k,s.ranks t k,?_⟩
  intro U i l n Y a
  exact j (Set.mem_iUnion.mpr ⟨n,Y,U,i,a,l⟩)

include s b in
theorem coherent_gap [P.PreservesMonomorphisms] [P.PreservesEpimorphisms]
    (F : ∀ n, B n ⥤ A)
    [∀ n, (F n).PreservesMonomorphisms] [∀ n, (F n).PreservesEpimorphisms] :
    ∃ U, UnitObj U ∧ ∀ n Y, ¬ Occurs ((F n).obj Y) U := by
  obtain ⟨_,_,⟨U,i,l⟩,j⟩ := common_gap s b (fun n => F n ⋙ P)
  exact ⟨U,i,fun n Y a => j _ (map_unit P s.unit s.tensor i) l n Y (a.map P)⟩

end Counted
end ReturnComparison.Gaussian
