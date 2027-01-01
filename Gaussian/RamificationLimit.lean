import Gaussian.GeometricRamification

/-! Simultaneous lifting of the actual ramification subgroups,
without any surjectivity assumption on a proposed inverse system. -/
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
variable {a : φ.PresentsCover N α} {ι : Type*} (J : ι → Layer a)
  {s : ℝ}

def compatibleElements (g : ∀ i, (J i).group) : Prop :=
  ∀ i j (π : Onto (J j).group (J i).group),
    Restricts (J j).lower (J i).lower π → π (g j) = g i

omit [Integers.Large Λ] in
theorem images_compatible (z : Z) : compatibleElements J (fun i => (J i).proj z) :=
  fun _ _ _ r => proj_comp r z

theorem compact_lift [Nonempty ι] (d : DirectedFields J) {S : Set Z}
    (k : IsCompact S) (g : ∀ i, (J i).group) (c : compatibleElements J g)
    (m : ∀ i, g i ∈ (J i).proj '' S) :
    ∃ z ∈ S, ∀ i, (J i).proj z = g i := by
  classical
  let V (i : ι) : Set Z := (J i).proj ⁻¹' {g i}
  have l i : IsClosed (V i) := isClosed_singleton.preimage (J i).proj.hom.continuous
  have f (F : Finset ι) : (S ∩ ⋂ i ∈ F, V i).Nonempty := by
    obtain ⟨j,h⟩ := Directed.finset_le d F
    obtain ⟨z,b,e⟩ := m j
    refine ⟨z,b,mem_iInter₂.mpr fun i n => ?_⟩
    obtain ⟨π,r⟩ := exists_restricts (J j).lower (J i).lower (h i n)
    exact (proj_comp r z).symm.trans ((congrArg π e).trans (c i j π r))
  obtain ⟨z,b,h⟩ := k.inter_iInter_nonempty V l f
  exact ⟨z,b,mem_iInter.mp h⟩

theorem layer_ram (H : Layer a) (n : x.IsOver p)
    (A : (H.read x).Completion) (B : x.Completion) (s : ℝ) :
    (geoRam B s).map H.proj.hom.toMonoidHom = geoRam A s := by
  have := H.source.algClosed H.lower.act.constants_le
  exact geoRam_image H.action (H.lies _) n A B s

def RamFamily (x : α.Place) (s : ℝ) :=
  {g : ∀ i, (J i).group // compatibleElements J g ∧
    ∀ i (C : ((J i).read x).Completion), g i ∈ geoRam C s}

def ramRecord (n : x.IsOver p) (B : x.Completion) (s : ℝ) :
    geoRam B s → RamFamily J x s := fun z =>
  ⟨fun i => (J i).proj z, images_compatible J _,fun i C => by
    rw [← layer_ram (J i) n C B s]
    exact ⟨z,z.property,rfl⟩⟩

theorem ram_onto [Nonempty ι] (d : DirectedFields J) (n : x.IsOver p)
    (B : x.Completion) (s : ℝ) :
    Function.Surjective (ramRecord J n B s) := by
  rintro ⟨g,h,m⟩
  have hit (i) : g i ∈ (J i).proj '' (geoRam B s : Set Z) := by
    let C := (presents_completions (J i).source ((J i).read x)).some
    have k := m i C
    rw [← layer_ram (J i) n C B s] at k
    exact k
  obtain ⟨z,l,e⟩ := compact_lift J d (geoRam_compact B n s) g h hit
  exact ⟨⟨z,l⟩,Subtype.ext (funext e)⟩

theorem ram_record_eq (n : x.IsOver p) (B : x.Completion) (s : ℝ)
    (u w : geoRam B s) :
    ramRecord J n B s u = ramRecord J n B s w ↔
      u.val⁻¹ * w.val ∈ ⨅ i, (J i).ker := by
  unfold ramRecord RamFamily
  rw [Subtype.ext_iff,funext_iff,Subgroup.mem_iInf]
  apply forall_congr'
  intro i
  change (J i).proj.hom u = (J i).proj.hom w ↔ (J i).proj.hom (u.val⁻¹ * w.val) = 1
  rw [map_mul,map_inv,inv_mul_eq_one]

theorem ram_lie (a : φ.PresentsCover N α) (n : x.IsOver p) (B : x.Completion) (s : ℝ) :
    Function.Bijective (ramRecord (lieSystem a) n B s) := by
  have : Nonempty (LieIndex a) := (small_lie a univ_mem).nonempty
  refine ⟨fun u w k => ?_,ram_onto _ (lie_directed a) n B s⟩
  rw [ram_record_eq,lie_residual,Subgroup.mem_bot,inv_mul_eq_one] at k
  exact Subtype.ext k

theorem ram_finite [Motives.HasReadings Λ] (a : φ.PresentsCover N α)
    (h : CoversGal N γ) (n : x.IsOver p) (B : x.Completion) (s : ℝ) :
    Function.Surjective (ramRecord (finiteSystem a) n B s) ∧
      ∀ u w : geoRam B s,
        ramRecord (finiteSystem a) n B s u = ramRecord (finiteSystem a) n B s w ↔
          γ u = γ w := by
  have := finite_nonempty a
  refine ⟨ram_onto _ (finite_directed a) n B s,fun u w => ?_⟩
  rw [ram_record_eq,finite_residual a h,map_mul,map_inv,inv_mul_eq_one]
  exact and_iff_right (geoRam_mem ((geoRam B s).mul_mem ((geoRam B s).inv_mem u.2) w.2)).2

end Layer

end ReturnComparison.Gaussian
