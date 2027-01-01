import Gaussian.TrueCover
import GaussianModel.LanglandsGroup.Group.Morphisms

/-! One-sided splitting tests. The tested quotient may be different for
every open subgroup. There is no surjectivity assumption on the candidate.
The passage to an automorphism at each finite quotient is essential. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MulAction Set Function Filter Topology LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers

theorem finite_one_way {X A : Type} [Finite A] (f g : X → A) (P : A → Prop)
    (s : Surjective f) (refines : ∀ x y, g x = g y → f x = f y)
    (test : ∀ x, P (g x) → P (f x)) (z : X) (h : P (f z)) : P (g z) := by
  let i (a : A) := g (surjInv s a)
  have inj : Injective i := fun a b eq => by
    simpa [surjInv_eq] using refines _ _ eq
  have co (x : X) : i (f x) = g x := by
    obtain ⟨a, e⟩ := Finite.surjective_of_injective inj (g x)
    rw [← show a = f x from (surjInv_eq s a).symm.trans (refines _ _ e), e]
  let j (a : {a // ¬ P a}) : {a // ¬ P a} :=
    ⟨i a, fun m => a.property (by simpa [surjInv_eq] using test _ m)⟩
  have ji : Injective j := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  by_contra bad
  obtain ⟨a, e⟩ := Finite.surjective_of_injective ji ⟨g z, bad⟩
  have eq : a.val = f z := inj ((show i a = g z from congrArg Subtype.val e).trans (co z).symm)
  exact a.property (eq.symm ▸ h)

def Hits (U : Subgroup GalQ) (x : GalQ) : Prop := ∃ d : GalQ, d⁻¹ * x * d ∈ U

theorem hits_self {U : Subgroup GalQ} {x : GalQ} (m : x ∈ U) : Hits U x :=
  ⟨1, by simpa using m⟩

theorem hits_core {U : Subgroup GalQ} {x : GalQ} : Hits U.normalCore x ↔ x ∈ U.normalCore := by
  refine ⟨fun ⟨d, m⟩ => ?_, hits_self⟩
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
    (inferInstance : U.normalCore.Normal).conj_mem _ m d

theorem hits_congr {U : Subgroup GalQ} {x y : GalQ} (h : x⁻¹ * y ∈ U.normalCore) :
    Hits U x ↔ Hits U y := by
  have mem (d : GalQ) : (d⁻¹ * x * d)⁻¹ * (d⁻¹ * y * d) ∈ U := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      h d⁻¹
  exact exists_congr fun d => ⟨fun m =>
    by simpa only [mul_inv_cancel_left] using U.mul_mem m (mem d), fun m =>
    U.inv_mem_iff.mp ((U.mul_mem_cancel_right m).mp (mem d))⟩

variable {G : Type} [Group G] {π ρ : G →* GalQ}

def Tests (π ρ : G →* GalQ) : Prop :=
  ∀ U : Subgroup GalQ, IsOpen (U : Set GalQ) → ∀ z, Hits U (ρ z) → Hits U (π z)

theorem tests_symm (sur : Surjective π) (test : Tests π ρ) : Tests ρ π := by
  intro U op
  have o := ShtukaTheory.Galois.isOpen_normalCore op
  have := U.normalCore.quotient_finite_of_isOpen o
  let q : GalQ → GalQ ⧸ U.normalCore := QuotientGroup.mk
  let P (a : GalQ ⧸ U.normalCore) := ∃ x, q x = a ∧ Hits U x
  have val (x) : P (q x) ↔ Hits U x := by
    refine ⟨fun ⟨y, e, h⟩ => (hits_congr (QuotientGroup.eq.mp e)).mp h, fun h => ⟨x,rfl,h⟩⟩
  have k (x y : G) (h : q (ρ x) = q (ρ y)) : q (π x) = q (π y) := by
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul, ← hits_core]
    apply test _ o
    rw [hits_core, map_mul, map_inv]
    exact QuotientGroup.eq.mp h
  intro z h
  exact (val _).mp (finite_one_way (q ∘ π) (q ∘ ρ) P
    (QuotientGroup.mk_surjective.comp sur) k
    (fun x hx => (val _).mpr (test _ op _ ((val _).mp hx))) z ((val _).mpr h))

theorem transfers_of_tests (test : Tests π ρ) (z : G) :
    Transfers (ρ z) (π z) := by
  let I := {t : Qbar // ρ z t = t}
  let U (i : I) := stabilizer GalQ i.val
  have op (i) : IsOpen (U i : Set GalQ) :=
    stabilizer_isOpen_of_isIntegral (K := ℚ) i.val
  let C (i : I) := {d : GalQ | d⁻¹ * π z * d ∈ U i}
  have cl (i) : IsClosed (C i) :=
    ((U i).isClosed_of_isOpen (op i)).preimage
      (show Continuous fun d : GalQ => d⁻¹ * π z * d by fun_prop)
  have fin (s : Finset I) : ((univ : Set GalQ) ∩ ⋂ i ∈ s, C i).Nonempty := by
    let V := ⨅ i ∈ s, U i
    have o : IsOpen (V : Set GalQ) := by
      simp only [V, Subgroup.coe_iInf]
      exact isOpen_biInter_finset fun i _ => op i
    have mem : ρ z ∈ V := Subgroup.mem_iInf.mpr fun i =>
      Subgroup.mem_iInf.mpr fun _ => i.property
    obtain ⟨d, h⟩ := test V o z (hits_self mem)
    exact ⟨d, mem_univ _, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp h i) hi⟩
  obtain ⟨d, _, h⟩ := isCompact_univ.inter_iInter_nonempty C cl fin
  refine ⟨d, fun t ht => ?_⟩
  have k := mem_iInter.mp h (⟨t, ht⟩ : I)
  change (d⁻¹ * π z * d) t = t at k
  simpa [AlgEquiv.mul_apply] using congrArg d k


/-- Seeing a fixed point for the candidate forces one for the reference.
Only this direction of the test is needed, for every transitive finite set. -/
theorem conjugator_of_tests (sur : Surjective π) (test : Tests π ρ) :
    ∃! a : GalQ, ∀ z, ρ z * a = a * π z :=
  conjugator_of_fixed sur (transfers_of_tests (tests_symm sur test)) (transfers_of_tests test)

end ReturnComparison.Gaussian
