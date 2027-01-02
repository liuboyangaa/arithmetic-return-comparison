import Gaussian.AbsoluteHeight

/-! Two bounds on an endomorphism force a lower bound for the
degree of their meet via the diagonal of the image. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

theorem meet_nonneg (n : f ≠ 0) (m : f.Mor 0 (fun _ => U)) (k : f.Mor 0 (fun _ => V)) :
    0 ≤ ddeg (U ⊓ V) := by
  have d : (f.pair f).image ⊤ = (f.image ⊤).map (.pair 1 1) := by
    ext z
    rw [Lin.Map.mem_image,Lin.Sub.mem_map]
    simp only [Lin.Map.mem_image,Lin.Map.pair_apply,Mat.pair_app,Mat.one_app]
    constructor
    · rintro ⟨t,c,rfl⟩
      exact ⟨_,⟨t,c,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,c,rfl⟩,rfl⟩
      exact ⟨t,c,rfl⟩
  have r : 0 < rk (f.image ⊤) := by
    refine lt_of_le_of_ne (rk_nonneg _) (fun e => n ?_)
    have y := rk_eq_zero.mp e.symm
    apply Lin.Map.ext
    intro z
    have i : f z ∈ f.image ⊤ := Lin.Map.mem_image.mpr ⟨z,by simp,rfl⟩
    simpa [y] using i
  have q := (m.pair k).exact Bdl.top
  have j := m.bundle_image Bdl.top
  rw [d,deg_diag _ _ j] at q
  have e : (fun _ : Unit => U) ⊓ (fun _ => V) =
      (fun i => (0 : Unit → L.Div) i + (U ⊓ V)) := by ext;simp
  rw [e,deg_add_const,deg_zero,deg_zero,deg_zero,ht_top] at q
  have c := Bdl.inf (Bdl.top (L := L)) ((m.pair k).bundle_preimage₂ Bdl.bot)
  apply nonneg_of_mul_nonneg_right _ r
  have t : Bdl ((⊤ : L.Sub Unit) ⊓ (f.pair f).ker) := c
  linarith [ht_nonneg j,ht_nonneg t]

def bounded (L : Lin) [World L] : Subring (L.Map Unit Unit) where
  carrier := {p | ∃ D, p.Mor 0 (fun _ => D)}
  one_mem' := ⟨0,.one (fun _ => le_rfl)⟩
  zero_mem' := ⟨0,.zero⟩
  neg_mem' := by rintro f ⟨D,h⟩; exact ⟨D,h.neg⟩
  add_mem' := by
    rintro f g ⟨D,h⟩ ⟨E,l⟩
    exact ⟨D ⊔ E,(h.mono (fun _ => le_rfl) (fun _ => le_sup_left)).add
      (l.mono (fun _ => le_rfl) (fun _ => le_sup_right))⟩
  mul_mem' := by
    rintro f g ⟨D,h⟩ ⟨E,l⟩
    have t : f.Mor (fun _ => E) (fun _ => D + E) := by simpa using h.add_const E
    exact ⟨D+E,t.mul l⟩

end ScalarActions
end ReturnComparison.Gaussian
