import Gaussian.Joint

/-! A converse for the joint orbit theorem. The only tests needed
are first returns out of the inclusion sheet of each finite normal
layer. The return realizing each test can depend on the layer. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Function Set
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction

theorem detect_by_fields {C : Set GalQ} (cl : IsCompact C) {a : GalQ}
    (tests : ∀ (K : IntermediateField ℚ Qbar) [NumberField K] [IsGalois ℚ K],
      ∃ b ∈ C, a.toAlgHom.comp K.val = b.toAlgHom.comp K.val) : a ∈ C := by
  by_contra bad
  obtain ⟨t, sep⟩ := separate_compact levels_separate cl bad
  obtain ⟨K, nf, gal, sub⟩ := Motives.GalQ.exists_field ((t.fibre 1).mem_nhds (map_one t.q))
  obtain ⟨b,m,e⟩ := tests K
  have k : a⁻¹ * b ∈ K.fixingSubgroup := by
    intro x
    change a.symm (b x) = x
    have v : a x = b x := DFunLike.congr_fun e x
    rw [← v,AlgEquiv.symm_apply_apply]
  have w : t.q (a⁻¹ * b) = 1 := sub k
  rw [map_mul,map_inv,inv_mul_eq_one] at w
  exact sep b m w

variable {D : Lin} [World D] [Sheaves D] [Places D]
  {Z : Flow} {γ : Z →ₜ* GalQ} {c : GaussianFoundations.Curve D Z}
  {x : D.Place} {p : ℕ} {v : AlgebraicPrime}

theorem first_compact (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve D Z)
    (x : D.Place) (p : ℕ) : IsCompact (slice (atPlace γ c x p) 1) := by
  have e : slice (atPlace γ c x p) 1 =
      γ '' {z | z ∈ c.stab x ∧ Z.pos z = Real.log p} := by
    ext a
    rw [read_place]
    simp only [Int.cast_one, one_mul, mem_image, mem_ofPred_eq, and_assoc]
  rw [e]
  exact (compact_times γ (c.isClosed_stab x) _).image γ.continuous

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  {N : Cover Θ Z} {M : Cover Θ (.prod GalQ)} {k : CoversGal N γ}

def FirstTest (N : Cover Θ Z) (M : Cover Θ (.prod GalQ)) (c : GaussianFoundations.Curve D Z)
    (x : D.Place) (p : ℕ) (v : AlgebraicPrime) : Prop :=
  ∀ (K : IntermediateField ℚ Qbar) [NumberField K] [IsGalois ℚ K],
    ∀ f : K →ₐ[ℚ] Qbar,
      (∃ z ∈ c.stab x, Z.pos z = Real.log p ∧
        ActsOn N z (sheetEquiv M K K.val) (sheetEquiv M K f)) ↔
      ∃ b : GalQ, v.IsFrob b ∧ f = b.toAlgHom.comp K.val

theorem first_test_iff (r : Restricts N M (coverQuotient k)) (hp : v.p.Prime) :
    FirstTest N M c x p v ↔ atPlace γ c x p = localGroup v hp := by
  constructor
  · intro h
    apply group_of_first hp
    intro a
    constructor
    · intro m
      apply (local_first hp).mp
      apply detect_by_fields (show IsCompact (slice (localGroup v hp) 1) from
        all_residues_compact hp 1)
      intro K _ _
      obtain ⟨z,n,t,rfl⟩ := (read_place _ _).mp m
      obtain ⟨b,w,e⟩ := (h K ((γ z).toAlgHom.comp K.val)).mp
        ⟨z,n,by simpa using t,(sheet_action_iff r z _ _).mpr rfl⟩
      exact ⟨b,(local_first hp).mpr w,e⟩
    · intro u
      apply detect_by_fields (first_compact γ c x p)
      intro K _ _
      obtain ⟨z,m,t,act⟩ := (h K (a.toAlgHom.comp K.val)).mpr ⟨a,u,rfl⟩
      exact ⟨γ z,(read_place _ _).mpr ⟨z,m,by simpa using t,rfl⟩,
        (sheet_action_iff r z _ _).mp act⟩
  · intro e K _ _ f
    constructor
    · rintro ⟨z,n,t,act⟩
      refine ⟨_,(local_first hp).mp ?_,(sheet_action_iff r z _ _).mp act⟩
      rw [← e,read_place]
      exact ⟨z,n,by simpa using t,rfl⟩
    · rintro ⟨a,h,rfl⟩
      have m := (local_first hp).mpr h
      rw [← e,read_place] at m
      obtain ⟨z,n,t,rfl⟩ := m
      exact ⟨z,n,by simpa using t,(sheet_action_iff r z _ _).mpr rfl⟩

theorem first_to_joint (r : Restricts N M (coverQuotient k)) (hp : v.p.Prime)
    (h : FirstTest N M c x p v) : Compares N M c x p v :=
  joint_of_at r hp ((first_test_iff r hp).mp h)

open MeasureTheory ShtukaTheory.ModelOverPrimes

theorem stable_test (R : Realisation N D) (r : Restricts N M (coverQuotient k))
    (A : Zones D) (p : Nat.Primes)
    (same : A.primes.ord p =ᵐ[volume] R.curve.ord p) :
    Stable γ R.curve A p ↔ ∀ᵐ x ∂curveLaw R.curve p,
      FirstTest N M R.curve x p (mark A p x) := by
  constructor
  · intro ok
    filter_upwards [(zone_criterion (matches_of_cover R k) A p same).mp ok] with x h
    obtain ⟨_, hp, e, _⟩ := h
    exact (first_test_iff r hp).mpr e
  · intro all
    have sel := ae_mark A p
    unfold Stable
    rw [law_eq same] at sel ⊢
    filter_upwards [sel, all] with x s a v m z hz step
    have hp : (mark A p x).p.Prime := by rw [mark_prime]; exact p.property
    rw [(s _).mp m, ← local_first hp, ← (first_test_iff r hp).mp a, read_place]
    exact ⟨z,hz,by simpa using step,rfl⟩

end ReturnComparison.Gaussian
