import Gaussian.Estimate

/-! Normalization of the exact same cells by inertia Haar. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open scoped Classical ENNReal

variable {v : AlgebraicPrime} {j : ℕ} {g : GalQ}

theorem coset_card (hp : v.p.Prime) (h : g ∈ slice (localGroup v hp) j) (t : Level GalQ) :
    (cosetLaw hp j).real (block t (t.q g)) * (observed hp t).card = 1 := by
  let U (b : t.Q) := {i : localInertia hp | t.q i.val = b}
  have m (b) : MeasurableSet (U b) :=
    ((t.fibre b).preimage continuous_subtype_val).measurableSet
  have e : (cosetLaw hp j).real (block t (t.q g)) = (inertiaHaar hp).real (U 1) := by
    rw [Measure.real, Measure.real, ← coset_any hp h,Measure.map_apply (by fun_prop) (show MeasurableSet (block t (t.q g)) from (t.fibre _).measurableSet)]
    congr 2
    ext i
    simp [block,U]
  have d : Set.PairwiseDisjoint (observed hp t : Set t.Q) U := by
    intro i _ l _ ne
    exact disjoint_left.mpr fun _ r s => ne (Eq.trans (Eq.symm r) s)
  have all : (⋃ b ∈ observed hp t, U b) = univ := by
    refine eq_univ_iff_forall.mpr fun i => mem_iUnion₂.mpr ?_
    exact ⟨_,(observed_iff hp t _).mpr ⟨_,i.property,rfl⟩,rfl⟩
  have same (b) (a : b ∈ observed hp t) :
      (inertiaHaar hp).real (U b) = (inertiaHaar hp).real (U 1) := by
    obtain ⟨u,p,rfl⟩ := (observed_iff hp t b).mp a
    let k : localInertia hp := ⟨u,p⟩
    unfold Measure.real
    conv_lhs => rw [← map_mul_left_eq_self (inertiaHaar hp) k,
      Measure.map_apply (measurable_const_mul _) (m _)]
    congr 2
    ext i
    simp [U,k]
  have total := measureReal_biUnion_finset (μ := inertiaHaar hp) d (fun i _ => m i)
  rw [all,Finset.sum_congr rfl same, Finset.sum_const,nsmul_eq_mul] at total
  rw [e,mul_comm,← total]
  simp [Measure.real]

/-- Inequalities on the single cells suffice on the whole Borel space.
Separate the identity from the compact set of differences between a
closed core and the complement of its open neighborhood. -/
theorem block_le {μ ν : Measure GalQ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a : ∀ (t : Level GalQ) (b : t.Q), μ (block t b) ≤ ν (block t b)) : μ ≤ ν := by
  refine Measure.le_iff.mpr fun A _ => ?_
  rw [A.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun l => le_iInf fun op => (measure_mono l).trans ?_
  rw [op.measure_eq_iSup_isClosed μ]
  refine iSup_le fun C => iSup_le fun k => iSup_le fun cl => ?_
  let K := (fun p : GalQ × GalQ => p.1⁻¹ * p.2) '' (C ×ˢ Uᶜ)
  have cpt : IsCompact K :=
    (cl.isCompact.prod op.isClosed_compl.isCompact).image (by fun_prop)
  have no : 1 ∉ K := by
    rintro ⟨⟨f,g⟩,⟨m,n⟩,h⟩
    exact n (inv_mul_eq_one.mp h ▸ k m)
  obtain ⟨t,h⟩ := separate_compact levels_separate cpt no
  let s := (t.q '' C).toFinite.toFinset
  have ms (b : t.Q) : b ∈ s ↔ b ∈ t.q '' C := by simp [s]
  have low : C ⊆ ⋃ b ∈ s, block t b := fun y m =>
    mem_iUnion₂.mpr ⟨t.q y,(ms _).mpr ⟨y,m,rfl⟩,rfl⟩
  have high : (⋃ b ∈ s, block t b) ⊆ U := by
    intro y m
    obtain ⟨b,l,r⟩ := mem_iUnion₂.mp m
    obtain ⟨z,hz,rfl⟩ := (ms _).mp l
    apply by_contra
    intro ny
    have j : t.q y = t.q z := r
    exact h (z⁻¹*y) ⟨(z,y),⟨hz,ny⟩,rfl⟩ (by simp [j])
  have dis : Set.PairwiseDisjoint (s : Set t.Q) (block t) := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ r l => ne (Eq.trans (Eq.symm r) l)
  refine (measure_mono low).trans (le_trans ?_ (measure_mono high))
  simp only [measure_biUnion_finset dis (fun b _ => (t.fibre b).measurableSet)]
  exact Finset.sum_le_sum fun b _ => a t b

end ReturnComparison.Gaussian
