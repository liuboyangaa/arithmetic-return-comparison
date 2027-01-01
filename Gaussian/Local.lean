import Gaussian.Places
import Arithmetic
import Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ResidueFrobeniusFixedNumbers

/-! The integral local Weil subgroup, defined using the project's own
Frobenius and inertia predicates. All auxiliary levels are finite observations
of the one absolute Galois group. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.Abelian.Reference NumberField

variable {v : AlgebraicPrime} {g f : GalQ} {j : ℤ}

theorem frob_zpow_fixed (hp : v.p.Prime) (n : ℤ) : v.frob ^ n • v = v :=
  (MulAction.stabilizer GalQ v).zpow_mem (AlgebraicPrime.isFrob_frob hp).smul_eq n

theorem inertia_conj (hi : v.IsInertia g) (fix : f • v = v) :
    v.IsInertia (f * g * f⁻¹) := by
  have h := hi.conj f
  rwa [fix] at h

def localGroup (v : AlgebraicPrime) (hp : v.p.Prime) : Returns GalQ where
  carrier := {a | v.IsInertia ((v.frob ^ a.1.toAdd)⁻¹ * a.2)}
  one_mem' := by
    change v.IsInertia ((v.frob ^ (0 : ℤ))⁻¹ * 1)
    simpa using AlgebraicPrime.isInertia_one hp
  mul_mem' := by
    rintro ⟨m,x⟩ ⟨n,y⟩ hx hy
    change v.IsInertia ((v.frob ^ (m.toAdd + n.toAdd))⁻¹ * (x * y))
    have a : v.IsInertia ((v.frob ^ m.toAdd)⁻¹ * x) := hx
    have b : v.IsInertia ((v.frob ^ n.toAdd)⁻¹ * y) := hy
    have k : (v.frob ^ n.toAdd)⁻¹ • v = v :=
      inv_smul_eq_iff.mpr (frob_zpow_fixed hp n.toAdd).symm
    convert (inertia_conj a k).mul b using 1
    rw [zpow_add]
    group
  inv_mem' := by
    rintro ⟨m,x⟩ hx
    change v.IsInertia ((v.frob ^ (-m.toAdd))⁻¹ * x⁻¹)
    have a : v.IsInertia ((v.frob ^ m.toAdd)⁻¹ * x) := hx
    convert inertia_conj a.inv (frob_zpow_fixed hp m.toAdd) using 1
    rw [zpow_neg]
    group

theorem mem_local (hp : v.p.Prime) :
    g ∈ slice (localGroup v hp) j ↔ v.IsInertia ((v.frob ^ j)⁻¹ * g) := Iff.rfl

theorem local_inertia (hp : v.p.Prime) :
    g ∈ inertia (localGroup v hp) ↔ v.IsInertia g := by
  change g ∈ slice (localGroup v hp) 0 ↔ _
  rw [mem_local, zpow_zero, inv_one, one_mul]

theorem local_first (hp : v.p.Prime) :
    g ∈ slice (localGroup v hp) 1 ↔ v.IsFrob g := by
  rw [mem_local, zpow_one]
  have F := AlgebraicPrime.isFrob_frob hp
  refine ⟨fun h => ?_, F.isInertia⟩
  simpa [mul_assoc] using (inertia_conj h F.smul_eq).mul_isFrob F

theorem local_fixed (hp : v.p.Prime) (h : g ∈ slice (localGroup v hp) j) : g • v = v := by
  have e := ((mem_local hp).mp h).smul_eq
  rw [mul_smul, inv_smul_eq_iff, frob_zpow_fixed hp] at e
  exact e

/-- A finite-quotient factorization at a fixed absolute place. No
assumption on compatibility of independently selected finite lifts. -/
theorem residue_factor (hf : v.IsFrob f) (a : GalQ) (ha : a • v = v) (t : Level GalQ) :
    ∃ n : ℤ, ∃ i, v.IsInertia i ∧ t.q a = t.q (f ^ n * i) := by
  have iv := fixed_abs ha
  let C : Set GalQ := {δ | t.q δ ∈ Subgroup.zpowers (t.q f)}
  have closed : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro δ hδ
    exact ⟨_, fun γ h hγ => hδ (show t.q δ ∈ Subgroup.zpowers (t.q f) from
      (show t.q γ = t.q δ from h) ▸
      (show t.q γ ∈ Subgroup.zpowers (t.q f) from hγ)), t.fibre (t.q δ), rfl⟩
  let A := {x : Qbar // IsIntegral ℤ x}
  let B (x : A) : Set GalQ := {δ | v.abs (a x - δ x) < 1}
  have cl (x : A) : IsClosed (B x) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro δ hδ
    refine ⟨_, fun γ h hγ => ?_, (stabilizer_isOpen_of_isIntegral (K := ℚ) x.val).preimage
      (f := (δ⁻¹ * ·)) (by fun_prop), by simp⟩
    have e : γ x = δ x := δ.symm_apply_eq.mp h
    exact hδ (show v.abs (a x - δ x) < 1 from e ▸
      (show v.abs (a x - γ x) < 1 from hγ))
  have fin (s : Finset A) : (C ∩ ⋂ x ∈ s, B x).Nonempty := by
    obtain ⟨n, hn⟩ := Residue.exists_pow hf.1 iv s
    refine ⟨f ^ n, ?_, Set.mem_iInter₂.mpr fun x hx =>
      AlgebraicPrime.abs_sub_lt_trans hf.1 (hn x hx)
        ((v.abs.map_sub _ _).trans_lt (Residue.frob_pow hf n x.property))⟩
    change t.q (f ^ n) ∈ Subgroup.zpowers (t.q f)
    rw [map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨δ, m, ok⟩ := closed.isCompact.inter_iInter_nonempty B cl fin
  obtain ⟨n, e⟩ := Subgroup.mem_zpowers_iff.mp m
  have hi : v.IsInertia (a⁻¹ * δ) := by
    refine ⟨hf.1, fun x hx => ?_⟩
    rw [← iv, map_sub, AlgEquiv.mul_apply, show a ((a⁻¹ : GalQ) (δ x)) = δ x from a.apply_symm_apply _, v.abs.map_sub]
    exact Set.mem_iInter.mp ok ⟨x,hx⟩
  refine ⟨n, _, hi.inv, ?_⟩
  rw [map_mul, map_zpow, e, ← map_mul]
  group

end ReturnComparison.Gaussian
