import Gaussian.Density

/-! Two arithmetic projections on the same source flow give the same
finite characters. The compactness step keeps a single conjugator for
all fixed elements of an individual group element. It may still depend
on the element at this stage. -/
noncomputable section
namespace ReturnComparison.Gaussian
open Filter MeasureTheory MulAction ShtukaTheory Set
open GaussianFoundations GaussianFoundations.Zeros
open GaussianFoundations.Motives (exists_isFrobenius eventually_inertia_subset)
open GaussianFoundations.Motives.Conductors (Setting IsChar isChar_fixed)

variable {Z : Flow} {E : Energy Z} {κ : Measure Z} {S T : Spectrum Z}
  {γ δ : Z →ₜ* GalQ} {f : GalQ → ℂ}

/-- Compatibility is required only on the common measure, not between
the two spectra or their chosen Frobenius lifts. -/
theorem same_character [Riemann] (a : Setting E κ S γ) (b : Setting E κ T δ)
    (h : IsChar f) (z : Z) : f (γ z) = f (δ z) := by
  obtain ⟨σ, hs⟩ := h.exists_unitaryRep_char_eq₂ γ
  obtain ⟨τ, ht⟩ := h.exists_unitaryRep_char_eq₂ δ
  suffices σ.char = τ.char by simpa only [hs, ht] using congrFun this z
  obtain ⟨ι, _, _, π, op, e⟩ := h
  have val (x g d : GalQ) (m : (x * g * x⁻¹)⁻¹ * d ∈ π.ker) : f d = f g := by
    have eq : π (x * g * x⁻¹) = π d := by
      have l := congrArg (π (x * g * x⁻¹) * ·) (MonoidHom.mem_ker.mp m)
      rw [← map_mul, mul_inv_cancel_left, mul_one] at l
      exact l.symm
    rw [e, e, ← eq, map_mul, Matrix.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  apply crossing_characters a
  filter_upwards [eventually_inertia_subset (op.mem_nhds π.ker.one_mem)] with p hp prime j pos
  obtain ⟨g, fg⟩ := exists_isFrobenius prime
  filter_upwards [a.ae_conj prime pos op (hp prime) fg,
    b.ae_conj prime pos op (hp prime) fg] with u hu ku
  obtain ⟨x, mx⟩ := hu
  obtain ⟨y, my⟩ := ku
  rw [hs, ht]
  exact (val _ _ _ mx).trans (val _ _ _ my).symm

theorem move_open [Riemann] (a : Setting E κ S γ) (b : Setting E κ T δ) (z : Z)
    {U : Subgroup GalQ} (op : IsOpen (U : Set GalQ)) (h : γ z ∈ U) :
    ∃ d : GalQ, d⁻¹ * δ z * d ∈ U := by
  have := U.quotient_finite_of_isOpen op
  have eq : (fixedBy (GalQ ⧸ U) (γ z)).ncard = (fixedBy (GalQ ⧸ U) (δ z)).ncard := by
    exact_mod_cast same_character a b (isChar_fixed op) z
  have pos : 0 < (fixedBy (GalQ ⧸ U) (γ z)).ncard :=
    (ncard_pos (Set.toFinite _)).mpr ⟨(1 : GalQ), QuotientGroup.eq.mpr
      (by simpa using U.inv_mem h)⟩
  rw [eq] at pos
  obtain ⟨w, hw⟩ := (ncard_pos (Set.toFinite _)).mp pos
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective w
  refine ⟨d, ?_⟩
  rw [mul_assoc]
  exact QuotientGroup.eq.mp (show (↑d : GalQ ⧸ U) = ↑(δ z * d) from Eq.symm hw)

/-- One-sided transfer of all pointwise fixed elements. -/
def Transfers (x y : GalQ) : Prop :=
  ∃ d : GalQ, ∀ t : Qbar, x t = t → y (d t) = d t

theorem move_fixed [Riemann] (a : Setting E κ S γ) (b : Setting E κ T δ) (z : Z) :
    Transfers (γ z) (δ z) := by
  let I := {t : Qbar // γ z t = t}
  let U (i : I) := stabilizer GalQ i.val
  have op (i) : IsOpen (U i : Set GalQ) :=
    stabilizer_isOpen_of_isIntegral (K := ℚ) i.val
  let C (i : I) := {d : GalQ | d⁻¹ * δ z * d ∈ U i}
  have cl (i) : IsClosed (C i) :=
    ((U i).isClosed_of_isOpen (op i)).preimage
      (show Continuous fun d : GalQ => d⁻¹ * δ z * d by fun_prop)
  have fin (s : Finset I) : ((univ : Set GalQ) ∩ ⋂ i ∈ s, C i).Nonempty := by
    let V := ⨅ i ∈ s, U i
    have o : IsOpen (V : Set GalQ) := by
      simp only [V, Subgroup.coe_iInf]
      exact isOpen_biInter_finset fun i _ => op i
    have mem : γ z ∈ V := Subgroup.mem_iInf.mpr fun i =>
      Subgroup.mem_iInf.mpr fun _ => i.property
    obtain ⟨d, h⟩ := move_open a b z o mem
    exact ⟨d, mem_univ _, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp h i) hi⟩
  obtain ⟨d, _, h⟩ := isCompact_univ.inter_iInter_nonempty C cl fin
  refine ⟨d, fun t ht => ?_⟩
  have k := mem_iInter.mp h (⟨t, ht⟩ : I)
  change (d⁻¹ * δ z * d) t = t at k
  simpa [AlgEquiv.mul_apply] using congrArg d k

end ReturnComparison.Gaussian
