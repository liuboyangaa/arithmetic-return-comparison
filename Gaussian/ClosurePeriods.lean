import Gaussian.ClosureEmbeddings

/-! Periods retain their labels. A point over a specified spot
cannot be reassigned an unspecified local image by the argument. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
open QuaternionForms.Cone QuaternionForms.Spin
variable {D : Coordinates α}
namespace Coordinates
variable [α.Integral] (b : β.Extends α i (.fst _ G)) (R : D.Choices β i)

def orbit (s : Spot) (g : Flow.line × G) : Subgroup (Flow.line × G) :=
  β.periods (β.shift g ((R s).place b))

theorem orbit_image (s : Spot) (g : Flow.line × G) :
    (orbit b R s g : Set (Flow.line × G)) = range (fun t => g * mapAt b R s t * g⁻¹) :=
  (R s).periods_shift b g

theorem orbit_large (s : Spot) (g : Flow.line × G) : orbit b R s g ≠ ⊥ := by
  obtain ⟨σ,p⟩ := Scaled.exists_pos (D := (D.top s).M.G)
  intro e
  have y : g * mapAt b R s σ * g⁻¹ ∈ orbit b R s g :=
    (orbit_image b R s g).ge ⟨_,rfl⟩
  have z : (R s).ι σ = 1 := by
    rw [e,Subgroup.mem_bot] at y
    exact mul_left_cancel ((mul_inv_eq_one.mp y).trans (mul_one g).symm)
  rw [← (D.top s).M.π.pos_map,← Cocompact.pos_coe,← (R s).fst,z] at p
  simp at p

theorem specified {E : Type} [OpField E] {z : Special L E} {s : Spot}
    {o : α.Place} (a : (b.restrict z).finite = o.z.finite) (k : o.IsOver s) :
    ∃ g, β.periods z = orbit b R s g := by
  obtain ⟨_,m⟩ := α.arithmetic
  obtain ⟨t,l⟩ := m.conjugate (D.above s) k
  exact b.exists_conj ((R s).restrict_place b) (t := t) (l.symm ▸ a)

theorem periodic {E : Type} [OpField E] {z : Special L E} (n : β.periods z ≠ ⊥) :
    ∃ s : Spot, ∃ g, β.periods z = orbit b R s g := by
  obtain ⟨_,m⟩ := α.arithmetic
  have := m.closed
  obtain ⟨o,k⟩ := m.curve.some.exists_place (b.periods_restrict n)
  obtain ⟨s,t⟩ := o.exists_spot
  exact ⟨s,specified b R ((congrArg Special.finite k.symm).trans (Special.finite_map ..)) t⟩

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
