import Gaussian.Closed
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! Inertia at a chosen absolute place, rather than at an unspecified
conjugate place. We obtain the full finite inertia image by restriction
and use the p-power cyclotomic extension to produce nonidentity elements. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory NumberField
open GaussianFoundations.Motives.GalQ (res)
open IsCyclotomicExtension.Rat (ramificationIdxIn_eq_of_prime_pow finrank)

variable {v w : AlgebraicPrime}

theorem inertia_image (hp : v.p.Prime) (K : IntermediateField ℚ Qbar) [IsGalois ℚ K] :
    (inertia (localGroup v hp)).map (res K) =
    ((v.ideal hp).under (𝓞 K)).inertia Gal(K/ℚ) := by
  ext τ
  have e := lift_galois (j := 0) hp K τ
  simp only [pow_zero, pow_one, Nat.cast_zero] at e
  exact e.symm

theorem cyclotomic_image (hp : v.p.Prime) (k : ℕ)
    (K : IntermediateField ℚ Qbar) [NumberField K] [IsGalois ℚ K]
    [IsCyclotomicExtension {v.p ^ (k+1)} ℚ K] :
    (inertia (localGroup v hp)).map (res K) = ⊤ := by
  have := Fact.mk hp
  let P := (v.ideal hp).under (𝓞 K)
  have p : (v.p : 𝓞 K) ∈ P := by
    rw [Ideal.mem_under, map_natCast]
    exact AlgebraicPrime.p_mem_ideal hp
  have := GaussianFoundations.Motives.Arithmetic.liesOver hp p
  rw [inertia_image]
  apply Subgroup.eq_top_of_card_eq
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/ℚ))
      (Ideal.span {(v.p : ℤ)}) P, ramificationIdxIn_eq_of_prime_pow v.p k K,
    IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, finrank (v.p ^ (k+1)) K, Nat.totient_prime_pow_succ hp]

theorem inertia_nontrivial (hp : v.p.Prime) :
    ∃ a : GalQ, v.IsInertia a ∧ a ≠ 1 := by
  have := Fact.mk hp
  let m := v.p ^ (1 + 1)
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar m
  let K := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ Qbar K hζ).mpr rfl
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton m ℚ K
  have : NumberField K := {}
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have big : 1 < Nat.card Gal(K/ℚ) := by
    rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, finrank m K, show m = v.p ^ (1 + 1) from rfl,
      Nat.totient_prime_pow_succ hp, pow_one]
    exact lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega))
  have : Nontrivial Gal(K/ℚ) := Finite.one_lt_card_iff_nontrivial.mp big
  obtain ⟨τ, ne⟩ := exists_ne (1 : Gal(K/ℚ))
  have ht : τ ∈ (inertia (localGroup v hp)).map (res K) := by
    rw [cyclotomic_image hp 1 K]
    trivial
  obtain ⟨a, ha, e⟩ := ht
  exact ⟨a, (local_inertia hp).mp ha, fun h => ne (e.symm.trans (by rw [h, map_one]))⟩

theorem antichain (hv : v.p.Prime) (hw : w.p.Prime) :
    inertia (localGroup v hv) ≤ inertia (localGroup w hw) ↔ v = w := by
  constructor
  · intro le
    obtain ⟨a, h, ne⟩ := inertia_nontrivial hv
    exact fixed_unique ne h.smul_eq ((local_inertia hw).mp (le ((local_inertia hv).mpr h))).smul_eq
  · rintro rfl
    exact le_rfl

theorem local_compact (hp : v.p.Prime) :
    IsCompact (inertia (localGroup v hp) : Set GalQ) := by
  exact all_residues_compact hp 0

theorem conj_inertia (hv : v.p.Prime) (hw : w.p.Prime) {g : GalQ} :
    (∀ u ∈ inertia (localGroup v hv), g * u * g⁻¹ ∈ inertia (localGroup w hw)) ↔
    g • v = w := by
  constructor
  · intro carr
    obtain ⟨u, hu, ne⟩ := inertia_nontrivial hv
    have nz : g * u * g⁻¹ ≠ 1 := by
      intro h
      exact ne (by simpa [mul_assoc] using congrArg (g⁻¹ * · * g) h)
    exact fixed_unique nz (hu.conj g).smul_eq
      ((local_inertia hw).mp (carr _ ((local_inertia hv).mpr hu))).smul_eq
  · intro eq u hu
    have m := ((local_inertia hv).mp hu).conj g
    rw [eq] at m
    exact (local_inertia hw).mpr m

theorem conjugate_all (hv : v.p.Prime) (hw : w.p.Prime) {g : GalQ} (m : g • v = w)
    {n : ℤ} {x : GalQ} (h : x ∈ slice (localGroup v hv) n) :
    g * x * g⁻¹ ∈ slice (localGroup w hw) n := by
  subst w
  cases n with
  | ofNat k => exact local_conj hv h g
  | negSucc k =>
    have hi : x⁻¹ ∈ slice (localGroup v hv) ((k+1 : ℕ) : ℤ) := by
      simpa using slice_inv h
    rw [show Int.negSucc k = -((k+1 : ℕ) : ℤ) by omega]
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using slice_inv (local_conj hv hi g)

def naturalMove (hv : v.p.Prime) (hw : w.p.Prime) (g : GalQ) (m : g • v = w) :
    BranchMap (localGroup v hv) (localGroup w hw) :=
  induceBranch g ((conj_inertia hv hw).mpr m)

theorem natural_move_classification (hv : v.p.Prime) (hw : w.p.Prime) :
    Function.Surjective (fun g : {g : GalQ // g • v = w} =>
      naturalMove hv hw g.val g.property) ∧
    ∀ a b : {g : GalQ // g • v = w},
      naturalMove hv hw a.val a.property = naturalMove hv hw b.val b.property ↔
      w.IsInertia (a.val * b.val⁻¹) := by
  have rep (g : {g : GalQ // g • v = w}) :
      (naturalMove hv hw g.val g.property).realizes g.val := fun _ _ => rfl
  constructor
  · intro e
    obtain ⟨g, h, carries⟩ := e.classify levels_separate (local_compact hw)
    let a : {g : GalQ // g • v = w} := ⟨g, (conj_inertia hv hw).mp carries⟩
    exact ⟨a, (BranchMap.same_map levels_separate (local_compact hw) (rep a) h).mpr (by
      change g * g⁻¹ ∈ _
      rw [mul_inv_cancel]
      exact Subgroup.one_mem _)⟩
  · intro a b
    exact (BranchMap.same_map levels_separate (local_compact hw) (rep a) (rep b)).trans
      (local_inertia hw)

theorem natural_rigidity (hv : v.p.Prime) (hw : w.p.Prime)
    (e : BranchMap (localGroup v hv) (localGroup w hw)) :
    (∀ T : Sheet GalQ, Function.Bijective (e.app T)) ∧
    ∀ (T : Sheet GalQ) (n : ℤ) (x y : GalQ)
      (hx : x ∈ slice (localGroup v hv) n) (hy : y ∈ slice (localGroup w hw) n)
      (z : Branch (localGroup v hv) T.X), e.app T (step hx z) = step hy (e.app T z) := by
  obtain ⟨⟨g, m⟩, rfl⟩ := (natural_move_classification hv hw).1 e
  let b := naturalMove hw hv g⁻¹ (inv_smul_eq_iff.mpr m.symm)
  constructor
  · intro T
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨b.app T, ?_, ?_⟩
    · intro z
      induction z using Quotient.ind with
      | _ z =>
        change branch (localGroup v hv) (g⁻¹ • g • z) = branch _ z
        rw [inv_smul_smul]
    · intro z
      induction z using Quotient.ind with
      | _ z =>
        change branch (localGroup w hw) (g • g⁻¹ • z) = branch _ z
        rw [smul_inv_smul]
  · intro T n x y hx hy z
    have moved := conjugate_all hv hw m hx
    rw [step_independent hy moved]
    induction z using Quotient.ind with
    | _ z =>
      change branch (localGroup w hw) (g • x • z) = branch _ ((g*x*g⁻¹) • g • z)
      rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

theorem common_mark (hv : v.p.Prime) (hw : w.p.Prime)
    (e : BranchMap (localGroup v hv) (localGroup w hw)) (u : AlgebraicPrime) :
    (∃ a : GalQ, e.realizes a ∧ a • u = w) ↔ u = v := by
  constructor
  · rintro ⟨a, k, h⟩
    have eq := (conj_inertia hv hw).mp (BranchMap.carries levels_separate (local_compact hw) k)
    exact MulAction.injective a (h.trans eq.symm)
  · rintro rfl
    obtain ⟨a, k, l⟩ := e.classify levels_separate (local_compact hw)
    exact ⟨a, k, (conj_inertia hv hw).mp l⟩

end ReturnComparison.Gaussian
