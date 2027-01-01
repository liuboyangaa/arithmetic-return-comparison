import Gaussian.TimeLeaves
import Gaussian.Components

/-! The components of the full homogeneous orbit, before any kernel
quotient. The label space is given the actual Galois coset topology. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set Topology MulAction
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives (HasReadings)
variable {Z : Flow} {H : Subgroup Z} {p : Nat.Primes}
  {v : AlgebraicPrime} {γ : Z →ₜ* GalQ}

theorem projection_open (sur : Function.Surjective γ) :
    IsOpenQuotientMap γ := by
  have op : IsOpenQuotientMap (motion γ) :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap (quotient_motion γ sur)
  exact ⟨sur,γ.continuous,isOpenMap_snd.comp op.isOpenMap⟩

theorem dense_image (m : Carries γ H p v) :
    closure (γ '' (H : Set Z)) = (stabilizer GalQ v : Set GalQ) := by
  refine Subset.antisymm (closure_minimal ?_ (closed_decomposition v)) ?_
  · exact image_subset_iff.mpr fun _ k => carries_fixed m k
  obtain ⟨_,hp,e,_⟩ := m
  rw [← dense_return_labels hp]
  refine closure_mono (iUnion_subset fun n g b => ?_)
  rw [← e] at b
  obtain ⟨z,d,_,h⟩ := along_iff.mp b
  exact ⟨z,d,h⟩

def fullMark (γ : Z →ₜ* GalQ) (v : AlgebraicPrime) (x : Z ⧸ H) : AlgebraicPrime :=
  γ x.out • v

theorem fullMark_mk_of_dense (m : closure (γ '' (H : Set Z)) = (stabilizer GalQ v : Set GalQ)) (z : Z) :
    fullMark γ v (↑z : Z ⧸ H) = γ z • v := by
  have e : γ ((↑z : Z ⧸ H).out⁻¹ * z) • v = v :=
    m.le (subset_closure ⟨_,QuotientGroup.eq.mp (Quotient.out_eq (↑z : Z ⧸ H)),rfl⟩)
  rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff] at e
  exact e.symm

theorem same_component_of_dense (m : closure (γ '' (H : Set Z)) = (stabilizer GalQ v : Set GalQ)) {x y : Z ⧸ H}
    (h : y ∈ connectedComponent x) : fullMark γ v x = fullMark γ v y := by
  apply AlgebraicPrime.ext (show (fullMark γ v x).p = (fullMark γ v y).p by rfl)
  apply AbsoluteValue.ext
  intro b
  let U := {u : Z ⧸ H | (fullMark γ v x).abs b = (fullMark γ v u).abs b}
  have c : IsClopen (QuotientGroup.mk ⁻¹' U) := by
    simpa [U, preimage, fullMark_mk_of_dense m, eq_comm] using
      (((AlgebraicPrime.locConst_abs b).isLocallyConstant v).isClopen_fiber
        ((fullMark γ v x).abs b)).preimage (show Continuous γ from γ.continuous)
  have q := QuotientGroup.isQuotientMap_mk H
  exact (show IsClopen U from ⟨q.isClosed_preimage.mp c.1,q.isOpen_preimage.mp c.2⟩
    ).connectedComponent_subset (x := x) rfl h

theorem component_iff_of_dense (m : closure (γ '' (H : Set Z)) = (stabilizer GalQ v : Set GalQ)) (sur : Function.Surjective γ)
    (ker : ∀ z, γ z = 1 → z ∈ connectedComponent (1 : Z)) (x y : Z ⧸ H) :
    y ∈ connectedComponent x ↔ fullMark γ v x = fullMark γ v y := by
  refine ⟨same_component_of_dense m,fun h => ?_⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  rw [fullMark_mk_of_dense m,fullMark_mk_of_dense m] at h
  have ne : a⁻¹ * b ∈ closure (γ ⁻¹' (γ '' (H : Set Z))) := by
    apply (projection_open sur).isOpenMap.preimage_closure_subset_closure_preimage
    rw [m,mem_preimage,SetLike.mem_coe,mem_stabilizer_iff,
      map_mul,map_inv,mul_smul,inv_smul_eq_iff]
    exact h.symm
  let f (z : Z) := (↑(a*z) : Z ⧸ H)
  have cf : Continuous f := QuotientGroup.continuous_mk.comp (continuous_const_mul _)
  have eq : f (a⁻¹*b) = ↑b := by simp [f]
  rw [← eq]
  refine (show a⁻¹ * b ∈ f ⁻¹' connectedComponent (↑a : Z ⧸ H) from
    closure_minimal ?_ (isClosed_connectedComponent.preimage cf) ne)
  rintro z ⟨u,k,e⟩
  have w := cf.mapsTo_connectedComponent 1
    (ker (z*u⁻¹) (by simp [e]))
  have r : f (z*u⁻¹) = f z := QuotientGroup.eq.mpr (by simpa [mul_assoc] using k)
  rw [r,show f 1 = ↑a by simp [f]] at w
  exact w

theorem component_space_of_dense (m : closure (γ '' (H : Set Z)) = (stabilizer GalQ v : Set GalQ)) (sur : Function.Surjective γ)
    (ker : ∀ z, γ z = 1 → z ∈ connectedComponent (1 : Z)) :
    ∃ E : ConnectedComponents (Z ⧸ H) ≃ₜ (GalQ ⧸ stabilizer GalQ v),
      ∀ z : Z, E (↑(↑z : Z ⧸ H)) = ↑(γ z) := by
  apply same_fibres
    (ConnectedComponents.isQuotientMap_coe.comp (QuotientGroup.isQuotientMap_mk H))
    ((QuotientGroup.isQuotientMap_mk (stabilizer GalQ v)).comp
      (projection_open sur).isQuotientMap)
  intro a b
  simp only [Function.comp_apply,ConnectedComponents.coe_eq_coe',component_iff_of_dense m sur ker,
    fullMark_mk_of_dense m,QuotientGroup.eq,mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]

theorem fullMark_mk (m : Carries γ H p v) (z : Z) :
    fullMark γ v (↑z : Z ⧸ H) = γ z • v :=
  fullMark_mk_of_dense (dense_image m) z

theorem same_component (m : Carries γ H p v) {x y : Z ⧸ H}
    (h : y ∈ connectedComponent x) : fullMark γ v x = fullMark γ v y :=
  same_component_of_dense (dense_image m) h

theorem component_iff (m : Carries γ H p v) (sur : Function.Surjective γ)
    (ker : ∀ z, γ z = 1 → z ∈ connectedComponent (1 : Z)) (x y : Z ⧸ H) :
    y ∈ connectedComponent x ↔ fullMark γ v x = fullMark γ v y :=
  component_iff_of_dense (dense_image m) sur ker x y

theorem component_space (m : Carries γ H p v) (sur : Function.Surjective γ)
    (ker : ∀ z, γ z = 1 → z ∈ connectedComponent (1 : Z)) :
    ∃ E : ConnectedComponents (Z ⧸ H) ≃ₜ (GalQ ⧸ stabilizer GalQ v),
      ∀ z : Z, E (↑(↑z : Z ⧸ H)) = ↑(γ z) :=
  component_space_of_dense (dense_image m) sur ker

theorem cover_orbit_components {Λ : Lin} [World Λ] [Large Λ] [HasReadings Λ]
    {Θ : Theta Λ} {N : Cover Θ Z} (k : CoversGal N γ) (m : Carries γ H p v) :
    ∃ E : ConnectedComponents (Z ⧸ H) ≃ₜ (GalQ ⧸ stabilizer GalQ v),
      ∀ z : Z, E (↑(↑z : Z ⧸ H)) = ↑(γ z) :=
  component_space m (cover_onto k) (fun z => (cover_components k z).mp)

end ReturnComparison.Gaussian
