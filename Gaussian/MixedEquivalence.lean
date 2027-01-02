import Gaussian.MixedKernels
import Gaussian.WreathRigidity

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}
variable {Γ : Type} [Group Γ] {π : A →* Γ} {ρ : B →* Γ}
variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A]
    [IsTopologicalGroup B]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [CompactSpace A] [CompactSpace B] [FirstCountableTopology B]
    [T2Space B] [CompactSpace ρ.ker] [Nonempty P]

theorem gives_equiv (u : ∀ j, Continuous (p j)) (v : ∀ j, Continuous (q j))
    (l : Detects p) (d : Detects q) (a : Surjective π) (s : Surjective ρ)
    (f : ∀ x y, (∀ j, p j x = q j y) → IsConj (π x) (ρ y))
    (mks : WreathRigidity.HasMarkers Γ) (inv : ∀ j (y z : B), q j (z * y * z⁻¹) = q j y)
    (b : π.ker ≃ₜ* ρ.ker) (k : ∀ j (x : π.ker), p j x.val = q j (b x).val)
    (c : Rich F) (m : Mixed F G p q) :
    ∃ w : A ≃ₜ* B, (∀ x, ρ (w x) = π x) ∧ ∀ j x, p j x = q j (w x) := by
  obtain ⟨g,h⟩ := exact_mixed u v c m
  have t (j) : p j 1 = q j 1 := by simpa using k j 1
  obtain ⟨z,r⟩ := h.hom t d
  obtain ⟨y,hy⟩ := WreathRigidity.simultaneous mks a (g := ρ.comp z)
    (fun x => f x (z x) (fun j => r j x))
  obtain ⟨t,rfl⟩ := s y
  let o : A →* B := (MulAut.conj t⁻¹).toMonoidHom.comp z
  have e (x : A) : ρ (o x) = π x := by
    change ρ (t⁻¹ * z x * (t⁻¹)⁻¹) = π x
    rw [map_mul, map_mul, map_inv, map_inv, ← MonoidHom.comp_apply, ← hy]
    simp [mul_assoc]
  have h' (j x) : p j x = q j (o x) := (r j x).trans (inv j _ t⁻¹).symm
  have i := automatic u v h' d
  let w := MulEquiv.ofBijective o ⟨inject h' l,onto v d a i e h' b k⟩
  exact ⟨ContinuousMulEquiv.mk' (w.toEquiv.toHomeomorphOfContinuousClosed i i.isClosedMap)
    (map_mul w),e,h'⟩

end MixedMoments
end ReturnComparison.Gaussian
