import Gaussian.Transfer

/-! Motion quotients using the upstream Flow, including the topological
quotient condition. No topology on a set of representatives is imposed. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Topology
open GaussianFoundations (Flow)
open GaussianFoundations.Motives.Conductors (map_real)

variable {Z : Flow} (γ : Z →ₜ* GalQ)

def motion : Z →* Motion GalQ := Z.posHom.prod γ.toMonoidHom

theorem motion_continuous : Continuous (motion γ) :=
  (continuous_ofAdd.comp Z.continuous_pos).prodMk γ.continuous

theorem motion_surjective (sur : Function.Surjective γ) : Function.Surjective (motion γ) := by
  rintro ⟨t, σ⟩
  obtain ⟨z, rfl⟩ := sur σ
  refine ⟨Z.real (t.toAdd - Z.pos z) * z, Prod.ext ?_ ?_⟩
  · change Multiplicative.ofAdd (Z.pos _) = t
    simp
  · change γ (_ * z) = γ z
    rw [map_mul, map_real, one_mul]

theorem quotient_motion (sur : Function.Surjective γ) :
    IsQuotientMap (motion γ) := by
  have h : IsProperMap (motion γ) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨motion_continuous γ, fun K c => ?_⟩
    have k := Z.isCompact_preimage_pos
      (c.image (continuous_toAdd.comp continuous_fst))
    exact k.of_isClosed_subset (c.isClosed.preimage (motion_continuous γ))
      (fun z hz => ⟨motion γ z, hz, rfl⟩)
  exact h.isClosedMap.isQuotientMap h.continuous (motion_surjective γ sur)

theorem compact_times {H : Subgroup Z} (cl : IsClosed (H : Set Z)) (t : ℝ) :
    IsCompact {a | a ∈ H ∧ (motion γ a).1.toAdd = t} :=
  (Z.isCompact_preimage_pos (isCompact_singleton (x := t))).inter_left cl

def marked (sur : Function.Surjective γ) (H : Subgroup Z) (cl : IsClosed (H : Set Z))
    (T : ℝ) (first : ∃ z ∈ H, Z.pos z = T)
    (dvd : ∀ z ∈ H, ∃ n : ℤ, Z.pos z = n * T) : Marked GalQ T where
  A := Z
  q := motion γ
  quotientMap := quotient_motion γ sur
  H := H
  periods := dvd
  first := first
  compact := compact_times γ cl

end ReturnComparison.Gaussian
