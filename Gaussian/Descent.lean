import Gaussian.TrueCover

/-! Component descent with the compact-open topology. This also treats
infinite subextensions and an arbitrary totally disconnected target. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Topology Set Function
open GaussianFoundations GaussianFoundations.Integers

variable {A B T : Type} [Group A] [Group B] [Group T]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
  {f : A →ₜ* B}

def overGroup (f : A →ₜ* B) (H : Subgroup B) : Subgroup A := H.comap f.toMonoidHom

def overMap (f : A →ₜ* B) (H : Subgroup B) : overGroup f H →ₜ* H where
  toFun x := ⟨f x, x.property⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

theorem over_quotient (oq : IsOpenQuotientMap f) (H : Subgroup B) :
    IsQuotientMap (overMap f H) := by
  have op : IsOpenMap (overMap f H) := oq.isOpenMap.restrictPreimage (H : Set B)
  apply op.isQuotientMap (overMap f H).continuous
  rintro ⟨b, hb⟩
  obtain ⟨x, rfl⟩ := oq.surjective b
  exact ⟨⟨x, hb⟩, rfl⟩

theorem over_components (ker : ∀ x, f x = 1 ↔ x ∈ connectedComponent (1 : A))
    (H : Subgroup B) (x : overGroup f H) :
    overMap f H x = 1 ↔ x ∈ connectedComponent 1 := by
  rw [Subtype.ext_iff]
  change f x = 1 ↔ _
  rw [ker]
  constructor
  · intro hx
    let i (y : connectedComponent (1 : A)) : overGroup f H :=
      ⟨y, show f y ∈ H from (ker y).mpr y.property ▸ H.one_mem⟩
    have a : Continuous i := continuous_subtype_val.subtype_mk _
    have b : PreconnectedSpace (connectedComponent (1 : A)) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
    let u : connectedComponent (1 : A) := ⟨x, hx⟩
    let v : connectedComponent (1 : A) := ⟨1, mem_connectedComponent⟩
    exact a.mapsTo_connectedComponent v (show u ∈ connectedComponent v by
      rw [PreconnectedSpace.connectedComponent_eq_univ v]; trivial)
  · exact fun h => continuous_subtype_val.mapsTo_connectedComponent _ h

variable [TotallyDisconnectedSpace T]

theorem unique_descent (hq : IsQuotientMap f)
    (ker : ∀ x, f x = 1 ↔ x ∈ connectedComponent (1 : A))
    (r : A →ₜ* T) : ∃! s : B →ₜ* T, ∀ a, s (f a) = r a := by
  have same (x y : A) (e : f x = f y) : r x = r y := by
    have hx := (ker (y⁻¹ * x)).mp (by rw [map_mul, map_inv, e, inv_mul_cancel])
    have h := r.continuous.mapsTo_connectedComponent 1 hx
    simp [inv_mul_eq_one] at h
    exact h.symm
  let s := r ∘ surjInv hq.surjective
  have e (a : A) : s (f a) = r a := same _ _ (surjInv_eq _ _)
  have co : Continuous s := hq.continuous_iff.mpr (by
    rw [show s ∘ f = r from funext e]; exact r.continuous)
  have mul (b c : B) : s (b*c) = s b * s c := by
    obtain ⟨x, rfl⟩ := hq.surjective b
    obtain ⟨y, rfl⟩ := hq.surjective c
    rw [← map_mul, e, map_mul, e, e]
  have one : s 1 = 1 := by simpa using e 1
  refine ⟨⟨⟨⟨s, one⟩, mul⟩, co⟩, e, ?_⟩
  intro t ht
  exact ContinuousMonoidHom.ext (hq.surjective.forall.mpr fun a => (ht a).trans (e a).symm)

/-- The exact pullback on representations, including the compact-open
topologies. The compact lifting condition is proved below for these flows. -/
def descentHomeo (hq : IsQuotientMap f)
    (ker : ∀ x, f x = 1 ↔ x ∈ connectedComponent (1 : A))
    (lift : ∀ K : Set B, IsCompact K → ∃ J, IsCompact J ∧ f '' J = K) :
    (B →ₜ* T) ≃ₜ (A →ₜ* T) := by
  let back (r : A →ₜ* T) := (unique_descent hq ker r).choose
  have e (r : A →ₜ* T) : ∀ x, back r (f x) = r x := (unique_descent hq ker r).choose_spec.1
  refine { toFun := fun s => s.comp f
           invFun := back
           left_inv := fun s => ((unique_descent hq ker (s.comp f)).choose_spec.2 s (fun _ => rfl)).symm
           right_inv := fun r => ContinuousMonoidHom.ext (e r)
           continuous_toFun := ContinuousMonoidHom.continuous_comp_left f
           continuous_invFun := ?_ }
  rw [(ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous_iff,
    ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  obtain ⟨J, hj, rfl⟩ := lift K hK
  have op := (ContinuousMap.isOpen_setOfPred_mapsTo hj hU).preimage
    (ContinuousMonoidHom.isInducing_toContinuousMap A T).continuous
  convert op using 1
  ext r
  change MapsTo (back r) (f '' J) U ↔ MapsTo r J U
  rw [mapsTo_image_iff, show back r ∘ f = r from funext (e r)]

variable {Z : Flow} {γ : Z →ₜ* GalQ}

theorem gal_open (sur : Surjective γ) : IsOpenQuotientMap γ := by
  apply MonoidHom.isOpenQuotientMap_of_isQuotientMap
  have h : IsQuotientMap (Prod.snd : Motion GalQ → GalQ) :=
    isOpenMap_snd.isQuotientMap continuous_snd (fun y => ⟨(1, y), rfl⟩)
  exact h.comp (quotient_motion γ sur)

theorem lift_compact (sur : Surjective γ) (H : Subgroup GalQ) (K : Set H) (hc : IsCompact K) :
    ∃ J, IsCompact J ∧ overMap γ H '' J = K := by
  let J := {x : overGroup γ H | x.val ∈ Z.ker ∧ overMap γ H x ∈ K}
  refine ⟨J, ?_, ?_⟩
  · have eq : Subtype.val '' J = (Z.ker : Set Z) ∩ γ ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
        exact ⟨hu, _, hk, rfl⟩
      · rintro ⟨m, y, hy, e⟩
        have mem : γ x ∈ H := e ▸ y.property
        refine ⟨⟨x, mem⟩, ⟨m, ?_⟩, rfl⟩
        rwa [show overMap γ H ⟨x, mem⟩ = y from Subtype.ext e.symm]
    rw [IsEmbedding.subtypeVal.isCompact_iff, eq]
    exact Z.isCompact_ker.inter_right ((hc.image continuous_subtype_val).isClosed.preimage γ.continuous)
  · refine Subset.antisymm (image_subset_iff.mpr fun _ m => m.2) ?_
    intro y hy
    obtain ⟨z, e⟩ := motion_surjective γ sur (1, y.val)
    have a : γ z = y.val := congrArg Prod.snd e
    have b : z ∈ Z.ker := congrArg Prod.fst e
    let x : overGroup γ H := ⟨z, show γ z ∈ H from a.symm ▸ y.property⟩
    have d : overMap γ H x = y := Subtype.ext a
    exact ⟨x, ⟨b, d.symm ▸ hy⟩, d⟩

/-- Every subgroup inherits the same component-kernel property.
In particular no finite index assumption is needed. -/
def restrictedDescent (sur : Surjective γ)
    (ker : ∀ x, γ x = 1 ↔ x ∈ connectedComponent (1 : Z)) (H : Subgroup GalQ) :
    (H →ₜ* T) ≃ₜ (overGroup γ H →ₜ* T) :=
  descentHomeo (over_quotient (gal_open sur) H) (over_components ker H) (lift_compact sur H)

end ReturnComparison.Gaussian
