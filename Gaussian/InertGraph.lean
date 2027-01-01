import Gaussian.MeasureDescent
import GaussianModel.QuaternionForms.Tree.Main

/-! The off-identity crossing measure already forces the entire image
filtration. We do not assume the two rotation shapes coincide. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set QuaternionForms
open QuaternionForms.Supplement QuaternionForms.Ram
open scoped ENNReal

variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [Scaled G']
  {F F' : Type} [VField F] [VComplete F] [VField F'] [VComplete F']
  {S : Scaling F G} {S' : Scaling F' G'} {Δ : Disc S} {Δ' : Disc S'}
  {U : Shape G} {V : Shape G'} {π : ScaledHom G G'} {s : ℝ}

theorem pushed_density (a : Δ.Obeys U) (b : Δ'.Obeys V)
    (u : Function.Surjective π)
    (e : Δ'.crossing = (Δ.crossing.map π).restrict {1}ᶜ) :
    V.density 1 1 = (U.push π u).density 1 1 := by
  apply Supplement.density_eq one_ne_zero rfl rfl
  have m := (isOpen_unequal (D := G') 1 1).measurableSet
  rw [unequal_self one_ne_zero] at m ⊢
  rw [← b.crossing,e,Measure.restrict_restrict_of_subset (by simp),U.measure_push]
  simp only [Measure.restrict_map π.continuous.measurable m,preimage_ofPred_eq,
    π.pos_map,a.crossing]

variable [Scaled.Discrete G]

theorem inert_graph (U : Shape G) {x : G} (h : pos x = 0) :
    (x,1) ∈ U.graph ↔ U.H = ⊤ ∨ U.density 1 1 x = ⊤ := by
  rw [← rot_mem_iff]
  by_cases top : U.H = ⊤
  · simp [top]
  have m : x ∈ QuaternionForms.inertia G := QuaternionForms.mem_inertia.mpr h
  rw [density_inertia m (U.rot_mem x),newton_eq_top_iff top,or_iff_right top]
  simp only [one_mul]
  exact ⟨fun a => ⟨_,a,rfl⟩, fun ⟨b,k,r⟩ => (show U.rot x = b from Subtype.ext r).symm ▸ k⟩

theorem same_tame_graph {W : Shape G} (e : U.density 1 1 = W.density 1 1)
    {x : G} (h : pos x = 0) :
    (x,1) ∈ U.graph ↔ (x,1) ∈ W.graph := by
  have k : U.H ≠ ⊤ ↔ W.H ≠ ⊤ := by
    rw [← density_self_eq_top one_ne_zero,← density_self_eq_top one_ne_zero,e]
  rw [inert_graph U h,inert_graph W h,e,not_iff_not.mp k]

theorem ramification_image (u : Function.Surjective π)
    (e : Δ'.crossing = (Δ.crossing.map π).restrict {1}ᶜ) (s : ℝ) :
    (Δ.ram s).map (π : G →* G') = Δ'.ram s := by
  have := Scaled.Discrete.map π u
  obtain ⟨U,a,_⟩ := Δ.exists_obeys
  obtain ⟨V,b,_⟩ := Δ'.exists_obeys
  have d := pushed_density a b u e
  rcases le_or_gt s 0 with l|p
  · have x : Δ.ram s = QuaternionForms.inertia G :=
      (Δ.ram_le s).antisymm (Δ.ram_zero ▸ Δ.descends_ram.anti l)
    have y : Δ'.ram s = QuaternionForms.inertia G' :=
      (Δ'.ram_le s).antisymm (Δ'.ram_zero ▸ Δ'.descends_ram.anti l)
    rw [x,y,Ram.map_inertia u]
  rcases le_or_gt s 1 with l|p'
  · ext y
    rw [Subgroup.mem_map,b.mem_ram_iff p l,rot_mem_iff]
    constructor
    · rintro ⟨x,k,rfl⟩
      obtain ⟨t,m⟩ := (a.mem_ram_iff p l).mp k
      have i : pos (π x) = 0 := (π.pos_map x).trans t
      exact ⟨i,(same_tame_graph d i).mpr ((U.mem_map ..).mpr ⟨x,rfl,rot_mem_iff.mp m⟩)⟩
    · rintro ⟨t,m⟩
      obtain ⟨x,k,g⟩ := (U.mem_map ..).mp ((same_tame_graph d t).mp m)
      have j : π x = y := k
      exact ⟨x,(a.mem_ram_iff p l).mpr
        ⟨(π.pos_map x).symm.trans (j.symm ▸ t),rot_mem_iff.mpr g⟩,j⟩
  refine Ram.map_ram_of_gt u e (Ram.crossing_inertia Δ) ?_ p'
  have k : V.measure 1 1 = (U.measure 1 1).map π := by
    rw [← U.measure_push 1 1 π u]
    exact congrArg (haar G' |>.withDensity) d
  rw [b.crossing_inertia,a.mixing_eq,k,Measure.restrict_map π.measurable measurableSet_inertia,
    show π ⁻¹' ↑(QuaternionForms.inertia G') = ↑(QuaternionForms.inertia G) by ext; simp]

end ReturnComparison.Gaussian
