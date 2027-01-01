import Gaussian.Trace

/-! Probability measures on the absolute Galois group from the masses
of conjugacy classes at every finite observation. This does not assume
surjectivity of the finite observations. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set TopologicalSpace
open scoped Classical

def block (t : Level GalQ) (b : t.Q) : Set GalQ := {g | t.q g = b}

theorem level_ext {μ ν : Measure GalQ} [IsFiniteMeasure μ]
    (eq : ∀ (t : Level GalQ) (b : t.Q), μ (block t b) = ν (block t b)) : μ = ν := by
  let C := {s : Set GalQ | ∃ (t : Level GalQ) (b : t.Q), s = block t b}
  have bas : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨t,b,rfl⟩
      exact t.fibre b
    · intro x U hx op
      obtain ⟨t,e⟩ := separate_compact levels_separate op.isClosed_compl.isCompact
        (show x ∉ Uᶜ from not_not.mpr hx)
      exact ⟨_,⟨t,t.q x,rfl⟩,rfl, fun y m => by_contra fun n => e y n (Eq.symm m)⟩
  have pi : IsPiSystem C := by
    rintro _ ⟨t,a,rfl⟩ _ ⟨u,b,rfl⟩ _
    exact ⟨t.pair u,(a,b),Set.ext fun _ => ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩⟩
  let z : Level GalQ := ⟨Unit,1,fun b => by simp [Subsingleton.elim b ()]⟩
  have all : univ ∈ C := ⟨z,(),Set.ext fun g => iff_of_true trivial (show z.q g = () from Subsingleton.elim _ _)⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ)
    (BorelSpace.measurable_eq.trans bas.borel_eq_generateFrom) pi (iUnion_const _) (fun _ => all)
      (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨t,b,rfl⟩
  exact eq t b

def Central (μ : Measure GalQ) : Prop :=
  ∀ a : GalQ, μ.map (fun g => a * g * a⁻¹) = μ

def classLabels (t : Level GalQ) (x : GalQ) : Set t.Q :=
  range (fun a : GalQ => t.q (a * x * a⁻¹))

theorem class_union (t : Level GalQ) (x : GalQ) :
    classAt t x = ⋃ b ∈ classLabels t x, block t b := by
  ext y
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨a,e⟩
    refine ⟨_,⟨a⁻¹,rfl⟩,?_⟩
    change t.q y = t.q (a⁻¹ * x * (a⁻¹)⁻¹)
    simp only [inv_inv,map_mul,map_inv] at e ⊢
    rw [e]
    group
  · rintro ⟨_,⟨a,rfl⟩,h⟩
    change t.q y = t.q (a * x * a⁻¹) at h
    refine ⟨a⁻¹,?_⟩
    simp only [inv_inv,map_mul,map_inv] at h ⊢
    rw [h]
    group

theorem class_open (t : Level GalQ) (x : GalQ) : IsOpen (classAt t x) := by
  rw [class_union]
  exact isOpen_iUnion fun b => isOpen_iUnion fun _ => t.fibre b

variable {μ ν : Measure GalQ}

theorem block_conj (h : Central μ) (t : Level GalQ) (x : GalQ)
    {b : t.Q} (m : b ∈ classLabels t x) :
    μ (block t b) = μ (block t (t.q x)) := by
  obtain ⟨a,rfl⟩ := m
  have mb : MeasurableSet (block t (t.q (a*x*a⁻¹))) := (t.fibre _).measurableSet
  conv_lhs => rw [← h a,Measure.map_apply (by fun_prop) mb]
  congr 1
  ext y
  simp [block]

theorem central_mass (h : Central μ) (t : Level GalQ) (x : GalQ) :
    μ (classAt t x) = (classLabels t x).ncard * μ (block t (t.q x)) := by
  let s := (classLabels t x).toFinite.toFinset
  have e : classLabels t x = (s : Set t.Q) := by simp [s]
  have d : Set.PairwiseDisjoint (s : Set t.Q) (block t) := by
    intro a _ b _ ne
    exact Set.disjoint_left.mpr fun _ i j => ne (Eq.trans (Eq.symm i) j)
  rw [class_union,e]
  simp only [Finset.mem_coe]
  rw [measure_biUnion_finset d (fun _ _ => (t.fibre _).measurableSet)]
  rw [Finset.sum_congr rfl (fun b m => block_conj h t x (show b ∈ classLabels t x from
    by rw [e]; exact m)),Finset.sum_const,nsmul_eq_mul,Set.ncard_coe_finset]

theorem central_ext [IsFiniteMeasure μ] (h : Central μ) (k : Central ν)
    (eq : ∀ (t : Level GalQ) (x : GalQ), μ (classAt t x) = ν (classAt t x)) : μ = ν := by
  apply level_ext
  intro t b
  by_cases m : (block t b).Nonempty
  · obtain ⟨x, hx⟩ := m
    change t.q x = b at hx
    subst b
    have l := eq t x
    rw [central_mass h,central_mass k] at l
    have n := (Set.ncard_pos (classLabels t x).toFinite).mpr (Set.range_nonempty _)
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr n.ne') (by simp)).mp l
  · rw [Set.not_nonempty_iff_eq_empty.mp m,measure_empty,measure_empty]

end ReturnComparison.Gaussian
