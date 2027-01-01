import Gaussian.Minimum

/-! The maximal part with profinite zero-time kernel, given the
component theorem on dominating covers. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Filter Topology Set Function LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Z W : Flow}

theorem image_disconnected (f : GalQ →ₜ* Z.ker) (sur : Surjective f) :
    TotallyDisconnectedSpace Z.ker := by
  have oq : IsOpenQuotientMap f := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (.of_surjective_continuous sur f.continuous)
  have op := oq.isOpenMap
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr mem_connectedComponent)
  change x = 1
  by_contra h
  obtain ⟨K, _, _, sub⟩ := Motives.GalQ.exists_field
    (f.continuous.tendsto' 1 1 (map_one f) (compl_singleton_mem_nhds (Ne.symm h)))
  let V := K.fixingSubgroup.map f.toMonoidHom
  have openV : IsOpen (V : Set Z.ker) := op _ K.fixingSubgroup_isOpen
  have c : IsClopen (V : Set Z.ker) := ⟨V.isClosed_of_isOpen openV, openV⟩
  have m : x ∈ V := c.connectedComponent_subset (one_mem V) hx
  obtain ⟨a, ha, eq⟩ := m
  exact sub ha eq

theorem quotient_disconnected (q : Onto (.prod GalQ) Z) : TotallyDisconnectedSpace Z.ker := by
  let f := q.hom.comp (Flow.inr GalQ)
  have pos (a : GalQ) : Z.pos (f a) = 0 := (q.pos_hom _).trans (Flow.pos_inr _)
  let g : GalQ →ₜ* Z.ker :=
    ⟨f.toMonoidHom.codRestrict _ pos, f.continuous.subtype_mk _⟩
  apply image_disconnected g
  rintro ⟨x,hx⟩
  obtain ⟨z, rfl⟩ := q.surjective x
  have e : (Flow.prod GalQ).pos z = 0 := (q.pos_hom _).symm.trans hx
  have v : Flow.inr GalQ (Flow.snd GalQ z) = z :=
    Flow.prod_ext ((Flow.pos_inr _).trans e.symm) (Flow.snd_inr _)
  exact ⟨Flow.snd GalQ z, Subtype.ext (congrArg q v)⟩

theorem kill_component (q : Onto W Z) [TotallyDisconnectedSpace Z.ker]
    {x : W} (hx : x ∈ connectedComponent 1) (t : W.pos x = 0) : q x = 1 := by
  let f : W → Z.ker := fun u => ⟨Z.phase (q u), Z.pos_phase _⟩
  have ct : Continuous f := (Z.continuous_phase.comp q.hom.continuous).subtype_mk _
  have eq : f x = f 1 := by simpa only [connectedComponent_eq_singleton, mem_singleton_iff]
    using ct.mapsTo_connectedComponent 1 hx
  have m : Z.phase (q x) = Z.phase (q 1) := congrArg Subtype.val eq
  simpa [Flow.phase_apply, q.pos_hom, t] using m

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L]
    {Θ : Integers.Theta L} {M : Cover Θ (.prod GalQ)}

/-- For any component-complete arithmetic presentation, a subcover
has totally disconnected zero-time group exactly when it lies in the
Galois field. -/
theorem maximal_of_components (t : Motives.TrueFrobenius M)
    (comp : ∀ {Y : Flow} {B : Cover Θ Y} {γ : Y →ₜ* GalQ}, CoversGal B γ →
      ∀ y, γ y = 1 ↔ y ∈ connectedComponent (1 : Y))
    (N : Cover Θ Z) :
    N.field ≤ M.field ↔ TotallyDisconnectedSpace Z.ker := by
  constructor
  · intro le
    obtain ⟨q, _⟩ := exists_restricts M N le
    exact quotient_disconnected q
  · intro disc
    obtain ⟨Y,B,q,r,h,m⟩ := common_cover N M
    intro ι _ X hx
    obtain ⟨full,fix⟩ := h.mem.mp hx
    refine m.mem.mpr ⟨full, fun u hu => fix u (kill_component q ?_ ?_)⟩
    · apply (comp (over_true t m) u).mp
      change Flow.snd GalQ (r u) = 1
      rw [hu,map_one]
    · rw [← r.pos_hom u, hu]
      simp

end ReturnComparison.Gaussian
