import Gaussian.RamTopology

/-! Entire inverse limit groups, including noncompact time.
One compatible family determines one common time fibre. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

namespace Layer

variable {a : φ.PresentsCover N α} {I : Type*} (J : I → Layer a)

def groupLimit : Subgroup (∀ i, (J i).group) where
  carrier := {g | compatibleElements J g}
  one_mem' := fun _ _ π _ => map_one π.hom
  inv_mem' := by
    intro g c i j π r
    exact (map_inv π.hom (g j)).trans (congrArg Inv.inv (c i j π r))
  mul_mem' := by
    intro g h c d i j π r
    exact (map_mul π.hom (g j) (h j)).trans
      (congrArg₂ (· * ·) (c i j π r) (d i j π r))

def groupProfile : Z →ₜ* groupLimit J where
  toFun z := ⟨_,images_compatible J z⟩
  map_one' := Subtype.ext (funext fun i => map_one (J i).proj.hom)
  map_mul' z w := Subtype.ext (funext fun i => map_mul (J i).proj.hom z w)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => (J i).proj.hom.continuous) _

omit [Integers.Large Λ] in
theorem profile_eq (u w : Z) :
    groupProfile J u = groupProfile J w ↔ u⁻¹ * w ∈ ⨅ i, (J i).ker := by
  rw [Subtype.ext_iff,funext_iff,Subgroup.mem_iInf]
  apply forall_congr'
  intro i
  change (J i).proj.hom u = (J i).proj.hom w ↔ (J i).proj.hom (u⁻¹ * w) = 1
  rw [map_mul,map_inv,inv_mul_eq_one]

theorem same_clock (d : DirectedFields J) (g : groupLimit J) (i j : I) :
    (J i).group.pos (g.val i) = (J j).group.pos (g.val j) := by
  obtain ⟨k,l,m⟩ := d i j
  obtain ⟨π,r⟩ := exists_restricts (J k).lower (J i).lower l
  obtain ⟨ρ,t⟩ := exists_restricts (J k).lower (J j).lower m
  rw [← g.property i k π r,← g.property j k ρ t,π.pos_hom,ρ.pos_hom]

theorem lift_closed [Nonempty I] (d : DirectedFields J) {S : Set Z}
    (k : IsClosed S) (g : groupLimit J) (m : ∀ i, g.val i ∈ (J i).proj '' S) :
    ∃ z ∈ S, groupProfile J z = g := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let t := (J i).group.pos (g.val i)
  have h (j) : g.val j ∈ (J j).proj '' (Z.pos ⁻¹' {t} ∩ S) := by
    obtain ⟨z,b,e⟩ := m j
    refine ⟨z,⟨?_,b⟩,e⟩
    change Z.pos z = t
    rw [← (J j).proj.pos_hom,e]
    exact same_clock J d g j i
  obtain ⟨z,b,e⟩ := compact_lift J d
    ((Z.isCompact_preimage_pos isCompact_singleton).inter_right k) _ g.property h
  exact ⟨z,b.2,Subtype.ext (funext e)⟩

omit [Integers.Large Λ] in
theorem proper_profile [Nonempty I] : IsProperMap (groupProfile J) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine isProperMap_of_comp_of_t2 (groupProfile J).continuous
    ((J i).group.continuous_pos.comp ((continuous_apply i).comp
    (continuous_subtype_val (p := fun g => g ∈ groupLimit J)))) ?_
  change IsProperMap (fun z => (J i).group.pos ((J i).proj z))
  simp_rw [(J i).proj.pos_hom]
  exact Z.isProperMap_pos

theorem quotient_profile [Nonempty I] (d : DirectedFields J) :
    IsQuotientMap (groupProfile J) := by
  refine (proper_profile J).isClosedMap.isQuotientMap (groupProfile J).continuous fun g => ?_
  obtain ⟨z,_,b⟩ := lift_closed J d isClosed_univ g
    (fun i => by rw [image_univ,(J i).proj.surjective.range_eq]; trivial)
  exact ⟨z,b⟩

theorem lie_isomorphism (a : φ.PresentsCover N α) :
    ∃! e : Z ≃ₜ* groupLimit (lieSystem a), ∀ z, e z = groupProfile (lieSystem a) z := by
  have : Nonempty (LieIndex a) := (small_lie a univ_mem).nonempty
  refine quotient_span (ContinuousMonoidHom.id Z) _ .id
    (quotient_profile _ (lie_directed a)) fun z w => ?_
  rw [profile_eq,lie_residual,Subgroup.mem_bot,inv_mul_eq_one]
  rfl

theorem finite_isomorphism [Motives.HasReadings Λ] (a : φ.PresentsCover N α)
    (h : CoversGal N γ) :
    ∃! e : Flow.prod GalQ ≃ₜ* groupLimit (finiteSystem a), ∀ z,
      e (coverQuotient h z) = groupProfile (finiteSystem a) z := by
  have := finite_nonempty a
  let q := coverQuotient h
  refine quotient_span q.hom _ q.isOpenQuotientMap.isQuotientMap
    (quotient_profile _ (finite_directed a)) fun z w => ?_
  rw [profile_eq,finite_residual a h,← inv_mul_eq_one,← map_inv,← map_mul]
  change q (z⁻¹ * w) = 1 ↔ _
  exact ⟨fun u => ⟨(q.pos_hom _).symm.trans (by rw [u]; simp),
      (congrArg (Flow.snd GalQ) u).trans (map_one _)⟩,
    fun e => Flow.prod_ext (e.1.trans (by simp)) (e.2.trans (map_one _).symm)⟩

end Layer

end ReturnComparison.Gaussian
