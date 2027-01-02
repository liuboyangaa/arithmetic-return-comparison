import Gaussian.HullRestriction

noncomputable section
namespace ReturnComparison.Gaussian
namespace Window
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits Counted
universe u v u' v'
variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  {C : Type u'} [Category.{v'} C] [Abelian C]
  {X Y V W : A}

variable [MonoidalCategory C] [BraidedCategory C] {P : A ⥤ C}
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] (s : Relative P)

omit [BraidedCategory C] in
theorem induced_add : Arithmetic.Additive (s.r ∘ P.obj) := by
  intro S h
  have := h.mono_f
  have := h.epi_g
  exact s.add _ (h.map P)

omit [BraidedCategory C] in
theorem coherent_rules (one : torsionFree (s.r ∘ P.obj) (𝟙_ A))
    (mul : ∀ {Y Z}, torsionFree (s.r ∘ P.obj) Y → torsionFree (s.r ∘ P.obj) Z →
      torsionFree (s.r ∘ P.obj) (Y ⊗ Z))
    (flat : ∀ {Y}, torsionFree (s.r ∘ P.obj) Y → (tensorRight Y).PreservesMonomorphisms)
    (right : ∀ Y : A, (tensorRight Y).PreservesEpimorphisms) :
    FlatRules (s.r ∘ P.obj) :=
  ⟨induced_add s,fun X => s.rank.scale.pos (P.obj X),one,mul,flat,right⟩

omit [Abelian A] [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
theorem missed_rank (V : ℕ → C) :
    ∃ t : ℝ, 0 < t ∧ ∀ Y, Rigid.UnitObj Y → s.r Y = t → ¬ hull V Y := by
  have := exact_limits V
  have := exact_colimits V
  obtain ⟨t,j,k⟩ := misses _ (scarce (presented V) (hull V).ι s.rank)
  refine ⟨t,j,?_⟩
  intro Y i e h
  exact k ⟨⟨Y,h⟩,Y,i,Occurs.iso (Iso.refl Y),e⟩

include s in
theorem proper (U : ℕ → A) :
    ∃ X, Rigid.UnitObj X ∧ ¬ hull U X ∧ ¬ hull (P.obj ∘ U) (P.obj X) := by
  obtain ⟨t,j,k⟩ := missed_rank s (P.obj ∘ U)
  obtain ⟨X,i,w⟩ := s.ranks t j
  have h := k (P.obj X) (map_unit P s.unit s.tensor i) w
  exact ⟨X,i,fun a => h (restricts P s.unit s.tensor U a),h⟩

end Window
end ReturnComparison.Gaussian
