import Gaussian.MixedSurjection
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Subgroup

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}

variable {Γ : Type} [Group Γ] {π : A →* Γ} {ρ : B →* Γ}

theorem onto_all (a : Surjective π) {w : A →* B} (e : ∀ x, ρ (w x) = π x)
    (k : ∀ y : ρ.ker, ∃ x : π.ker, w x.val = y.val) : Surjective w := by
  intro y
  obtain ⟨x,f⟩ := a (ρ y)
  have m : y * (w x)⁻¹ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,f,mul_inv_cancel]
  obtain ⟨z,h⟩ := k ⟨_,m⟩
  exact ⟨z.val * x,by rw [map_mul,h];exact inv_mul_cancel_right _ _⟩

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B]
    [FirstCountableTopology B] [CompactSpace ρ.ker]

theorem onto (v : ∀ j, Continuous (q j)) (d : Detects q) (a : Surjective π)
    {w : A →* B} (c : Continuous w) (e : ∀ x, ρ (w x) = π x)
    (h : ∀ j x, p j x = q j (w x)) (b : π.ker ≃ₜ* ρ.ker)
    (k : ∀ j (x : π.ker), p j x.val = q j (b x).val) : Surjective w := by
  let f := (w.comp π.ker.subtype).codRestrict ρ.ker (fun x => (e x).trans x.2)
  let u := f.comp b.symm.toMulEquiv.toMonoidHom
  let r (j) (y : ρ.ker) := q j y.val
  have s : Detects r := fun y l => Subtype.ext (d _ l)
  have l : Continuous u :=
    ((c.comp continuous_subtype_val).subtype_mk _ : Continuous f).comp b.symm.continuous
  have z (j) (y) : r j (u y) = r j y := by
    change q j (w (b.symm y).val) = q j y.val
    rw [← h,k,b.apply_symm_apply]
  let _ : FirstCountableTopology ρ.ker := inferInstanceAs (FirstCountableTopology (ρ.ker : Set B))
  have t := recur (fun j => (v j).comp continuous_subtype_val) s u l z
  refine onto_all a e fun y => ?_
  obtain ⟨g,rfl⟩ := t y
  exact ⟨b.symm g,rfl⟩

end MixedMoments
end ReturnComparison.Gaussian
