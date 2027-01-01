import Gaussian.Simultaneous

/-! A separating integral generator on a finite normal layer and a
single integer divisible by its nonzero conjugate differences. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField MulAction Set

theorem generator_fix (K : IntermediateField ℚ Qbar) [NumberField K] :
    ∃ a : 𝓞 Qbar, a ≠ 0 ∧ stabilizer GalQ a = K.fixingSubgroup := by
  obtain ⟨x, h⟩ := Field.exists_primitive_element ℚ K
  have alg : IsAlgebraic ℤ (x : Qbar) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨m, nm, int⟩ := alg.exists_integral_multiple
  let b : 𝓞 Qbar := ⟨_, int⟩
  have fb : stabilizer GalQ b = K.fixingSubgroup := by
    ext g
    rw [mem_stabilizer_iff, RingOfIntegers.ext_iff, IntermediateField.mem_fixingSubgroup_iff]
    change g (m • (x : Qbar)) = m • (x : Qbar) ↔ _
    rw [zsmul_eq_mul, map_mul, map_intCast,
      mul_right_inj' (show (m : Qbar) ≠ 0 from by exact_mod_cast nm)]
    refine ⟨fun e y hy => ?_, fun f => f _ x.2⟩
    have key : ∀ u : K, u ∈ IntermediateField.adjoin ℚ ({x} : Set K) → g u = (u : Qbar) := by
      intro u hu
      induction hu using IntermediateField.adjoin_induction with
      | mem u hu => obtain rfl : u = x := hu; exact e
      | algebraMap r => simp
      | add _ _ _ _ hu hv => simp [hu, hv]
      | inv _ _ hu => simp [hu]
      | mul _ _ _ _ hu hv => simp [hu, hv]
    exact key ⟨y, hy⟩ (by rw [h]; trivial)
  by_cases nz : b = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [← fb, nz]
    ext
    simp
  exact ⟨b, nz, fb⟩

theorem level_generator (t : Level GalQ) :
    ∃ a : 𝓞 Qbar, a ≠ 0 ∧ (stabilizer GalQ a).Normal ∧ stabilizer GalQ a ≤ t.q.ker := by
  obtain ⟨K, _, gal, le⟩ := GaussianFoundations.Motives.GalQ.exists_field
    ((t.fibre 1).mem_nhds (map_one t.q))
  obtain ⟨a, ne, e⟩ := generator_fix K
  refine ⟨a, ne, ?_⟩
  rw [e]
  exact ⟨(InfiniteGalois.normal_iff_isGalois K).2 gal, le⟩

theorem integral_orbit_finite (a : 𝓞 Qbar) : (orbit GalQ a).Finite := by
  have op : IsOpen (stabilizer GalQ a : Set GalQ) := by
    convert stabilizer_isOpen_of_isIntegral (K := ℚ) a.val using 1
    exact Set.ext fun _ => RingOfIntegers.ext_iff
  have := (stabilizer GalQ a).quotient_finite_of_isOpen op
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (orbitEquivQuotientStabilizer GalQ a).symm)

theorem difference_multiple (a : 𝓞 Qbar) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ k : GalQ, k • a ≠ a → k • a - a ∣ (m : 𝓞 Qbar) := by
  classical
  let s := (integral_orbit_finite a).toFinset.erase a
  have ne : ∏ b ∈ s, (b - a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb =>
    sub_ne_zero.mpr (Finset.ne_of_mem_erase hb)
  obtain ⟨c, d, hd, e⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul ℤ 1 ne
  refine ⟨d, hd, fun k h => dvd_trans (Finset.dvd_prod_of_mem (fun b => b - a)
    (show k • a ∈ s from Finset.mem_erase.mpr ⟨h,
      (integral_orbit_finite a).mem_toFinset.mpr (mem_orbit a k)⟩)) ⟨c, ?_⟩⟩
  simpa only [zsmul_eq_mul, mul_one] using e

end ReturnComparison.Gaussian
