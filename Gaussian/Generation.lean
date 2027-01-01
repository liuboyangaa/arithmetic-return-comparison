import Gaussian.Projection

/-! Removing finitely many rational primes leaves a generating family
of arithmetic Frobenius lifts. This is a weak density statement. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Filter MeasureTheory MulAction
open GaussianFoundations GaussianFoundations.Zeros
open GaussianFoundations.Motives (IsFrobenius eventually_inertia_subset)
open GaussianFoundations.Motives.Conductors (Setting isChar_fixed)

variable {Z : Flow} {γ : Z →ₜ* GalQ} {E : Energy Z}
  {κ : Measure Z} {S : Spectrum Z}

theorem large_frobenius_generate (h : Setting E κ S γ)
    (U : Subgroup GalQ) (op : IsOpen (U : Set GalQ))
    (all : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g : GalQ, IsFrobenius p g → g ∈ U) :
    U = ⊤ := by
  have := Zeros.riemann Main.riemann
  obtain ⟨π, val⟩ := (isChar_fixed op).exists_unitaryRep_char_eq₂ γ
  let τ : URep Z := ⟨π.ι, 1, continuous_const, by simp, by simp⟩
  have ct (z : Z) : τ.char z = π.char 1 := by
    change (1 : Matrix π.ι π.ι ℂ).trace = (π.hom 1).trace
    rw [map_one]
  have grow := h.large U.normalCore (ShtukaTheory.Galois.isOpen_normalCore op)
  have same : π.char = τ.char := by
    apply crossing_characters h
    filter_upwards [all, grow] with p ok good hp j pos
    filter_upwards [good hp j pos] with z hz
    obtain ⟨g, f, e⟩ := hz
    have m : g ∈ U.normalCore := fun k => ok hp _ (f.conj k)
    have mz := (U.normalCore.mul_mem_cancel_left
      (U.normalCore.inv_mem (U.normalCore.pow_mem m j))).mp e
    rw [U.normalCore_eq_ker, MonoidHom.mem_ker] at mz
    have eq : fixedBy (GalQ ⧸ U) (γ z) = fixedBy (GalQ ⧸ U) (1 : GalQ) := by
      ext u
      change (toPermHom GalQ (GalQ ⧸ U) (γ z)) u = u ↔ _
      rw [mz]
      simp
    rw [ct, val]
    simp only [eq, map_one]
  have mean := average_fixed h U op
  have count (z : Z) :
      ((fixedBy (GalQ ⧸ U) (γ z)).ncard : ℝ) = (U.index : ℝ) := by
    have t := (congrFun same z).trans (ct z)
    rw [val] at t
    exact_mod_cast (show (fixedBy (GalQ ⧸ U) (γ z)).ncard = U.index by
      simpa [Subgroup.index, fixedBy] using t)
  have : U.FiniteIndex := finiteIndex_of_isOpen op
  apply Subgroup.index_eq_one.mp
  apply Nat.le_antisymm _ (Nat.pos_of_ne_zero U.index_ne_zero_of_finite)
  simpa only [count, integral_const, probReal_univ, one_smul, Nat.cast_le_one] using mean

end ReturnComparison.Gaussian
