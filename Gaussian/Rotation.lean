import Gaussian.SplitReconstruction
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Density
import GaussianModel.QuaternionForms.WeilGroup.CompactLieGroups

/-! Simultaneously remove every rotation seen by the disc while
preserving an arbitrary continuous projection to the absolute Galois
group. The section is built in the graph, allowing nontrivial H. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set QuaternionForms
open QuaternionForms.Supplement
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [Scaled G] {Y : Shape G}

theorem spin_lift (im : Y.image (QuaternionForms.inertia G) = ⊤)
    (π : G →ₜ* GalQ) :
    ∃ s : S3 →* G, Continuous s ∧ ∀ q : S3, pos (s q) = 0 ∧
      (s q, q) ∈ Y.graph ∧ π (s q) = 1 := by
  let J := Y.graph ⊓ (QuaternionForms.inertia G).prod ⊤
  have c : IsCompact (J : Set (G × S3)) :=
    (isCompact_inertia.prod isCompact_univ).inter_left Y.closed
  have : CompactSpace J := isCompact_iff_compactSpace.mp c
  let u := (MonoidHom.snd G S3).comp J.subtype
  have cu : Continuous u := continuous_subtype_val.snd
  have onto (q : S3) : ∃ x ∈ (⊤ : Subgroup J), u x = q := by
    obtain ⟨a,m,e⟩ := Y.mem_image.mp (im.ge (Subgroup.mem_top q))
    exact ⟨⟨(a,q),e,m,trivial⟩,trivial,rfl⟩
  obtain ⟨f,cf,sf,_,_⟩ := QuaternionForms.Weil.exists_factor
    (by simpa using (isCompact_univ : IsCompact (univ : Set J))) u cu onto
  let s := ((MonoidHom.fst G S3).comp J.subtype).comp f
  have cs : Continuous s := (continuous_subtype_val.comp cf).fst
  refine ⟨s,cs,fun q => ⟨(f q).property.2.1,?_,?_⟩⟩
  · have e : (s q, q) = (f q).val := Prod.ext rfl (sf q).symm
    rw [e]
    exact (f q).property.1
  · simpa using TotallyDisconnectedSpace.eq_of_continuous
      (fun x => π (s x)) (π.continuous.comp cs) q 1

theorem correct_rotation (im : Y.image (QuaternionForms.inertia G) = ⊤)
    (π : G →ₜ* GalQ) {u : G} (z : pos u = 0) :
    ∃ t : G, pos t = 0 ∧ π t = π u ∧ Rep Y t 1 := by
  obtain ⟨s,_,k⟩ := spin_lift im π
  obtain ⟨q,m⟩ := Y.onto u
  obtain ⟨zero,g,f⟩ := k q
  have e : pos (u * (s q)⁻¹) = 0 := by simp [zero,z]
  refine ⟨_,e,by simp [f],1,?_,by simp [e]⟩
  simpa only [Prod.inv_mk,Prod.mk_mul_mk,mul_inv_cancel] using mul_mem m (inv_mem g)

theorem density_right {t : G} (k : Rep Y t 1) (x : G) :
    Y.density 1 1 (x * t) = Y.density 1 1 x := by
  rw [((rep_u Y x).mul k).density,(rep_u Y x).density,mul_one]

theorem measure_right {t : G} (k : Rep Y t 1) :
    (Y.measure 1 1).map (· * t) = Y.measure 1 1 := by
  ext U m
  have h := measurable_mul_const t
  rw [Shape.measure,Measure.map_apply h m,withDensity_apply _ (h m),withDensity_apply _ m]
  conv_rhs =>
    rw [← map_mul_right_eq_self (haar G) t,
      setLIntegral_map m (by fun_prop) h]
  simp_rw [density_right k]

theorem rotation_invariant (im : Y.image (QuaternionForms.inertia G) = ⊤)
    (π : G →ₜ* GalQ) {u : G} (z : pos u = 0) (B : Set ℝ) (m : MeasurableSet B) :
    (((Y.measure 1 1).restrict (pos ⁻¹' B)).map π).map (· * π u) =
    ((Y.measure 1 1).restrict (pos ⁻¹' B)).map π := by
  obtain ⟨t,h,e,k⟩ := correct_rotation im π z
  have mπ : Measurable π := π.continuous.measurable
  have pre : (· * t) ⁻¹' (pos ⁻¹' B) = pos ⁻¹' B := by ext; simp [h]
  have q : ((Y.measure 1 1).restrict (pos ⁻¹' B)).map (· * t) =
      (Y.measure 1 1).restrict (pos ⁻¹' B) := by
    conv_rhs =>
      rw [← measure_right k, Measure.restrict_map (measurable_mul_const t)
        (measurable_pos m),pre]
  rw [Measure.map_map (by fun_prop) mπ,
    show (· * π u) ∘ π = π ∘ (· * t) by ext x; simp [e],
    ← Measure.map_map mπ (measurable_mul_const t),q]

end ReturnComparison.Gaussian
