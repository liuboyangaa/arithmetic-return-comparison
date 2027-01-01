import Gaussian.Euler

/-! Twisted Burnside averaging with normalized Haar measure on the
actual compact inertia subgroup. The proof works before any choice
of a quotient trivializing the inertia action. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Finset NumberField
open scoped Classical

variable {v : AlgebraicPrime} (hp : v.p.Prime) (F : IntermediateField ℚ Qbar)
  [NumberField F] {j : ℕ}

instance compact_inertia : CompactSpace (localInertia hp) :=
  isCompact_iff_compactSpace.mp (show IsCompact (localInertia hp : Set GalQ) from
    all_residues_compact hp 0)

def inertiaHaar : Measure (localInertia hp) := Measure.haarMeasure ⊤

instance haar_inertia : (inertiaHaar hp).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

instance prob_inertia : IsProbabilityMeasure (inertiaHaar hp) :=
  ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

instance right_inertia : (inertiaHaar hp).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have : IsProbabilityMeasure ((inertiaHaar hp).map (· * g)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const g) .univ]; simp⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

def motionEntry (j : ℕ) (x y : Fibre F) (i : localInertia hp) : ℝ :=
  if (v.frob ^ j * i.val) • x = y then 1 else 0

theorem integrable_entry (j : ℕ) (x y : Fibre F) :
    Integrable (motionEntry hp F j x y) (inertiaHaar hp) := by
  have : DiscreteTopology (Fibre F) := QuotientGroup.discreteTopology F.fixingSubgroup_isOpen
  have a : Continuous (fun i : localInertia hp => (v.frob ^ j * i.val) • x) := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact QuotientGroup.continuous_mk.comp
      ((continuous_const.mul continuous_subtype_val).mul_const g)
  have c : Continuous (motionEntry hp F j x y) :=
    (continuous_of_discreteTopology (f := fun t : Fibre F => if t = y then (1 : ℝ) else 0)).comp a
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [NumberField F] in
theorem entry_change (j : ℕ) {x y : Fibre F}
    (same : residueSheet hp F x = residueSheet hp F y) :
    (∫ i, motionEntry hp F j y y i ∂inertiaHaar hp) =
      ∫ i, motionEntry hp F j x y i ∂inertiaHaar hp := by
  obtain ⟨k,d⟩ := (residue_orbit hp F x y).mp same
  rw [← integral_mul_right_eq_self (motionEntry hp F j x y) k]
  simp only [motionEntry, Subgroup.coe_mul, ← mul_assoc, mul_smul, d]

theorem orbit_average [Fintype (Fibre F)] (j : ℕ) (x : Fibre F) :
    (∑ y : Fibre F with residueSheet hp F y = residueSheet hp F x,
      ∫ i, motionEntry hp F j y y i ∂inertiaHaar hp) =
      if ∀ t, residueSheet hp F x t ^ v.p ^ j = residueSheet hp F x t then (1 : ℝ) else 0 := by
  rw [sum_congr rfl (fun y h => entry_change hp F j (mem_filter.mp h).2.symm),
    ← integral_finsetSum _ (fun y _ => integrable_entry hp F j x y)]
  have e (i : localInertia hp) :
      (∑ y : Fibre F with residueSheet hp F y = residueSheet hp F x,
        motionEntry hp F j x y i) =
        if ∀ t, residueSheet hp F x t ^ v.p ^ j = residueSheet hp F x t then (1 : ℝ) else 0 := by
    have h : v.frob ^ j * i.val ∈ slice (localGroup v hp) j :=
      from_inertia (frob_slice hp j) i.property
    simp only [motionEntry,Finset.sum_ite_eq,mem_filter,mem_univ,true_and]
    rw [RingHom.ext_iff]
    simp only [residue_step hp F h]
  simp only [e,integral_const,probReal_univ,one_smul]

theorem average_trace (j : ℕ) :
    (∫ i : localInertia hp, fixedCount F.fixingSubgroup (v.frob ^ j * i.val)
      ∂inertiaHaar hp) = #(fixedResidues hp F j) := by
  have : Finite (Fibre F) := F.fixingSubgroup.quotient_finite_of_isOpen F.fixingSubgroup_isOpen
  let _ := Fintype.ofFinite (Fibre F)
  have eq (i : localInertia hp) : fixedCount F.fixingSubgroup (v.frob ^ j * i.val) =
      ∑ x : Fibre F, motionEntry hp F j x x i := by
    simp only [motionEntry,sum_boole,fixedCount,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have sub (x : Fibre F) (_ : x ∈ univ) : residueSheet hp F x ∈ reductions hp F :=
    (mem_reductions hp F _).mpr ⟨x,rfl⟩
  simp only [eq]
  rw [integral_finsetSum _ (fun x _ => integrable_entry hp F j x x),
    ← Finset.sum_fiberwise_of_maps_to sub, fixedResidues, natCast_card_filter]
  refine sum_congr rfl fun φ m => ?_
  obtain ⟨x,rfl⟩ := (mem_reductions hp F _).mp m
  exact orbit_average hp F j x

end ReturnComparison.Gaussian
