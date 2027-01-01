import Gaussian.Reconstruction
import Rigidity

/-! Describe the action on a sheet for any closed subgroup, with one
absolute lift. The subgroup can be non-normal and need not be open. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField Set
open GaussianFoundations.Motives.Arithmetic (exists_comp_eq exists_pow_hom)

variable {v : AlgebraicPrime} {j : ℕ} {H : Subgroup GalQ} {a : GalQ}

def residueAgrees (v : AlgebraicPrime) (hp : v.p.Prime)
    (j : ℕ) (H : Subgroup GalQ) (a : GalQ) : Prop :=
  ∀ x : 𝓞 Qbar, (∀ g ∈ H, g • x = x) → a • x - x ^ v.p ^ j ∈ v.ideal hp

theorem lift_closed (hp : v.p.Prime) (cl : IsClosed (H : Set GalQ)) :
    residueAgrees v hp j H a ↔ ∃ h ∈ H, a * h ∈ slice (localGroup v hp) j := by
  constructor
  · intro agree
    obtain ⟨ψ, sur, step⟩ := exists_pow_hom hp (AlgebraicPrime.p_mem_ideal hp) j
    let φ := (red v hp).comp (MulSemiringAction.toRingHom GalQ (𝓞 Qbar) a)
    have onto : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp (MulAction.surjective a)
    have eq : ∀ x, (∀ g ∈ H, g • x = x) → φ x = ψ x := fun x hx =>
      (Ideal.Quotient.eq.mpr (agree x hx)).trans (step x).symm
    obtain ⟨h, mem, he⟩ := exists_comp_eq cl onto sur eq
    refine ⟨h, mem, local_of_residue hp fun x hx => ?_⟩
    let b : 𝓞 Qbar := ⟨x, hx⟩
    have r : red v hp ((a * h) • b) = red v hp (b ^ v.p ^ j) := by
      rw [mul_smul]
      exact (he b).trans (step b)
    exact Ideal.Quotient.eq.mp r
  · rintro ⟨h, mem, lab⟩ x hx
    apply Ideal.Quotient.eq.mp
    have e := red_power hp lab x
    rw [mul_smul, hx h mem, ← map_pow] at e
    exact e

theorem lift_field (hp : v.p.Prime) (K : IntermediateField ℚ Qbar) :
    (∀ x : 𝓞 K, a • (algebraMap _ (𝓞 Qbar) x) -
      (algebraMap _ (𝓞 Qbar) x) ^ v.p ^ j ∈ v.ideal hp) ↔
      ∃ h ∈ K.fixingSubgroup, a * h ∈ slice (localGroup v hp) j := by
  rw [← lift_closed hp (InfiniteGalois.fixingSubgroup_isClosed K)]
  constructor
  · intro law x fixed
    have mem : (x : Qbar) ∈ K := (InfiniteGalois.fixedField_fixingSubgroup K).le
      fun g => congrArg Subtype.val (fixed g g.2)
    let b : 𝓞 K := ⟨⟨x, mem⟩, (isIntegral_algebraMap_iff (B := Qbar)).mp x.2⟩
    exact law b
  · intro h x
    refine h (algebraMap _ _ x) fun g hg => RingOfIntegers.ext ?_
    exact (IntermediateField.mem_fixingSubgroup_iff K g).mp hg _ x.val.property

theorem lift_galois (hp : v.p.Prime) (K : IntermediateField ℚ Qbar) [IsGalois ℚ K]
    (τ : Gal(K/ℚ)) :
    (∀ x : 𝓞 K, τ • x - x ^ v.p ^ j ∈ (v.ideal hp).under (𝓞 K)) ↔
      ∃ g ∈ slice (localGroup v hp) j, GaussianFoundations.Motives.GalQ.res K g = τ := by
  obtain ⟨a, rfl⟩ := GaussianFoundations.Motives.GalQ.res_surjective K τ
  have eq := lift_field (a := a) (j := j) hp K
  simp only [Ideal.mem_under, map_sub, map_pow, GaussianFoundations.Motives.GalQ.res_smul]
  rw [eq]
  constructor
  · rintro ⟨h, sub, lab⟩
    exact ⟨a * h, lab, by rw [map_mul, (GaussianFoundations.Motives.GalQ.res_eq_one K).mpr sub,
      mul_one]⟩
  · rintro ⟨g, lab, he⟩
    exact ⟨a⁻¹ * g, (GaussianFoundations.Motives.GalQ.res_eq_one K).mp
      (by rw [map_mul, map_inv, he, inv_mul_cancel]), by simpa using lab⟩

theorem realized_residue {Z : GaussianFoundations.Flow} {L : GaussianFoundations.Lin}
    [GaussianFoundations.World L] [GaussianFoundations.Sheaves L] [GaussianFoundations.Places L]
    {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} {x : L.Place} {p : ℕ}
    (ok : Realizes γ c x p v) (hp : v.p.Prime) (cl : IsClosed (H : Set GalQ)) :
    residueAgrees v hp j H a ↔
    ∃ z ∈ c.stab x, Z.pos z = j * Real.log p ∧ a⁻¹ * γ z ∈ H := by
  obtain ⟨_, _, eq, _⟩ := ok
  rw [lift_closed hp cl, ← eq]
  constructor
  · rintro ⟨h, hh, label⟩
    obtain ⟨z, mz, time, b⟩ := (read_place _ _).mp label
    exact ⟨z, mz, by simpa using time, by rwa [b, inv_mul_cancel_left]⟩
  · rintro ⟨z, mz, time, b⟩
    exact ⟨_, b, (read_place _ _).mpr ⟨z, mz, by simpa using time,
      (mul_inv_cancel_left _ _).symm⟩⟩

theorem inter_lifts (hp : v.p.Prime) {ι : Type*} [Nonempty ι]
    (H : ι → Subgroup GalQ) (closed : ∀ i, IsClosed (H i : Set GalQ))
    (dir : Directed (· ≥ ·) H) :
    residueAgrees v hp j (⨅ i, H i) a ↔ ∀ i, residueAgrees v hp j (H i) a := by
  have cl : IsClosed ((⨅ i, H i : Subgroup GalQ) : Set GalQ) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter closed
  rw [lift_closed hp cl]
  constructor
  · rintro ⟨h, hh, ha⟩ i
    exact (lift_closed hp (closed i)).mpr ⟨_, Subgroup.mem_iInf.mp hh i, ha⟩
  · intro all
    let C := (a * ·) ⁻¹' slice (localGroup v hp) j
    have k : IsCompact C := ((all_residues_compact hp j).isClosed.preimage
      (continuous_const_mul a)).isCompact
    have finite (s : Finset ι) : (C ∩ ⋂ i ∈ s, (H i : Set GalQ)).Nonempty := by
      obtain ⟨i, hi⟩ := dir.finset_le s
      obtain ⟨g, hg, lab⟩ := (lift_closed hp (closed i)).mp (all i)
      exact ⟨g, lab, mem_iInter.mpr fun t => mem_iInter.mpr fun ht => hi t ht hg⟩
    obtain ⟨g, lab, inAll⟩ := k.inter_iInter_nonempty (fun i => (H i : Set GalQ)) closed finite
    exact ⟨g, Subgroup.mem_iInf.mpr (mem_iInter.mp inAll), lab⟩

theorem whole_orbit {Z : GaussianFoundations.Flow} {L : GaussianFoundations.Lin}
    [GaussianFoundations.World L] [GaussianFoundations.Sheaves L] [GaussianFoundations.Places L]
    {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} {x : L.Place} {p : ℕ}
    (sur : Function.Surjective γ) (ok : Realizes γ c x p v)
    (N : Marked GalQ (Real.log p)) (tensor : ∀ g, g ∈ slice N.returns 1 ↔ v.IsFrob g) :
    atPlace γ c x p = N.returns ∧ (c.stab x).map (motion γ) = N.H.map N.q ∧
    ∃! E : (Z ⧸ reduced (motion γ) (c.stab x)) ≃ₜ N.orbit,
      Intertwines (motion γ) N.q (c.stab x) N.H E := by
  obtain ⟨_, hp, eq, re⟩ := ok
  have e := group_of_first hp N.returns tensor
  have k := reassemble N.q N.H _ N.periods
  rw [← e] at re
  have b := re.trans k
  exact ⟨eq.trans e.symm, b, compare_orbits _ _ (quotient_motion γ sur) N.quotientMap _ _ b⟩

end ReturnComparison.Gaussian
