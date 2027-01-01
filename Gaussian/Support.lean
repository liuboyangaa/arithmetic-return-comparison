import Gaussian.Reverse

/-! Recover the positive-degree local condition from the conductor
identity on all permutation characters, without a predetermined mark. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory MulAction Topology
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (Energy Spectrum Riemann)
open GaussianFoundations.Motives.Conductors (Setting exists_fixed reciprocal_field
  exists_cyclotomic)
open GaussianFoundations.Statement (Hecke)

variable {v : AlgebraicPrime} {Z : Flow} {E : Energy Z} {κ : Measure Z}
  {S : Spectrum Z} {γ : Z →ₜ* GalQ} {j : ℕ} {z : Z}

theorem fixed_continuous (U : Subgroup GalQ) (op : IsOpen (U : Set GalQ)) :
    Continuous fun g : GalQ => ((fixedBy (GalQ ⧸ U) g).ncard : ℝ) := by
  have := U.quotient_finite_of_isOpen op
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (U.normalCore_isClosed (U.isClosed_of_isOpen op))
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(o.preimage (continuous_const_mul g⁻¹)).mem_nhds
    (x := g) (by simp)] with d hd
  change g⁻¹ * d ∈ U.normalCore at hd
  rw [U.normalCore_eq_ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hd
  have eq : fixedBy (GalQ ⧸ U) d = fixedBy (GalQ ⧸ U) g := by
    ext y
    change (toPermHom GalQ (GalQ ⧸ U) d) y = y ↔ (toPermHom GalQ (GalQ ⧸ U) g) y = y
    rw [hd]
  rw [eq]

theorem support_hit [Riemann] (data : Setting E κ S γ)
    (hp : v.p.Prime) (pos : 0 < j) (hz : z ∈ (atDegree κ v.p j).support)
    (U : Subgroup GalQ) (op : IsOpen (U : Set GalQ)) (mem : γ z ∈ U) :
    Hits (slice (localGroup v hp) j) U := by
  obtain ⟨F, _, rfl⟩ := exists_fixed op
  have := F.fixingSubgroup.quotient_finite_of_isOpen op
  have : IsFiniteMeasure (atDegree κ v.p j) := data.finite hp pos
  let f (g : GalQ) : ℝ := (fixedBy (GalQ ⧸ F.fixingSubgroup) g).ncard
  have cont : Continuous f := fixed_continuous _ op
  have openT : IsOpen (Function.support fun w => f (γ w)) :=
    (cont.comp γ.continuous).isOpen_support
  have nz : 0 < (fixedBy (GalQ ⧸ F.fixingSubgroup) (γ z)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨(1 : GalQ), QuotientGroup.eq.mpr (by simpa using
      (F.fixingSubgroup.inv_mem mem))⟩
  have int : Integrable (fun w => f (γ w)) (atDegree κ v.p j) :=
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).comp_measurable
      γ.continuous.measurable
  have posi : 0 < ∫ w, f (γ w) ∂atDegree κ v.p j := by
    rw [integral_pos_iff_support_of_nonneg (fun w => Nat.cast_nonneg _) int]
    exact (Measure.mem_support_iff_forall z).mp hz _
      (openT.mem_nhds (show f (γ z) ≠ 0 from by unfold f; exact_mod_cast nz.ne'))
  apply positive_to_hit hp
  have eq := data.terms (reciprocal_field F) (Hecke.primitive_of_top _ rfl) Hecke.one_t hp pos
  rw [← eq]
  have non : (↑(∫ w, f (γ w) ∂atDegree κ v.p j) : ℂ) ≠ 0 := by exact_mod_cast posi.ne'
  rw [← integral_complex_ofReal] at non
  simpa only [f, Complex.ofReal_natCast, atDegree] using! non

theorem support_clock [Riemann] (data : Setting E κ S γ)
    (hp : v.p.Prime) (pos : 0 < j) (hz : z ∈ (atDegree κ v.p j).support)
    (t : Level GalQ) : Nonempty (Clock t {γ z} (slice (localGroup v hp) j)) := by
  let q := (v.p ^ j) ^ (2 * Nat.card t.Q)
  have nt : 0 < Nat.card t.Q := Nat.card_pos
  have n : 2 * Nat.card t.Q ≠ 0 := by omega
  have big : 1 < q := Nat.one_lt_pow n (Nat.one_lt_pow pos.ne' hp.one_lt)
  have : NeZero (q - 1) := ⟨by omega⟩
  have cop : v.p.Coprime (q-1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    have dvd : v.p ∣ q := (dvd_pow_self v.p pos.ne').trans (dvd_pow_self _ n)
    exact hp.not_dvd_one (by simpa [Nat.sub_sub_self big.le] using Nat.dvd_sub dvd bad)
  obtain ⟨c, op, valid⟩ := exists_cyclotomic (q - 1)
  obtain ⟨le, k⟩ := valid _ hp cop
  have fibres (b) : IsOpen {a : GalQ | c a = b} := by
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    refine ⟨_, fun d hd => ?_, op.preimage (continuous_const_mul a⁻¹), by simp⟩
    change c (a⁻¹ * d) = 1 at hd
    rw [map_mul, map_inv, inv_mul_eq_one] at hd
    exact hd.symm.trans ha
  have same (σ g : GalQ) (f : GaussianFoundations.Motives.IsFrobenius v.p σ)
      (i : (σ ^ j)⁻¹ * g ∈ GaussianFoundations.Motives.inertia v.p) :
      (c g).val = (v.p : ZMod (q - 1)) ^ j := by
    have e := le i
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow] at e
    rw [← e, Units.val_pow_eq_pow_val, k σ f]
  obtain ⟨σ, fs, iz⟩ := data.of_support hp pos hz
  have val := same σ (γ z) fs iz
  refine ⟨{ C := _, c := c, fibre := fibres, b := c (γ z), onX := ?_, onY := ?_, kills := ?_ }⟩
  · rintro _ rfl
    rfl
  · intro y hy
    apply Units.ext
    rw [val]
    have i := (mem_local hp).mp hy
    rw [zpow_natCast] at i
    exact same v.frob y (AlgebraicPrime.isFrob_frob hp).isFrobenius
      (subset_closure (Subgroup.subset_closure i.isInertia))
  · intro m hm a
    have div := clock_period hp.one_lt pos nt _ val m hm
    exact orderOf_dvd_iff_zpow_eq_one.mp
      ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard a)).trans div)

theorem support_somewhere [Riemann] (data : Setting E κ S γ)
    (hp : v.p.Prime) (pos : 0 < j) (hz : z ∈ (atDegree κ v.p j).support) :
    Somewhere v.p j (γ z) := by
  rw [somewhere_iff hp]
  by_contra bad
  obtain ⟨t, ht⟩ := separate_compact levels_separate
    (compact_saturation (all_residues_compact hp j)) bad
  obtain ⟨c⟩ := support_clock data hp pos hz t
  have hit := support_hit data hp pos hz _ (c.probe_open (γ z)) (by
    exact Subgroup.mem_zpowers _)
  obtain ⟨y, hy, a, e⟩ := c.detect (Set.mem_singleton (γ z)) hit
  exact ht _ ⟨y, hy, a, rfl⟩ e

end ReturnComparison.Gaussian
