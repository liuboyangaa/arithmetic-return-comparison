import Gaussian.Hits

/-! An asymmetric test of a candidate Galois projection. For a single
representative per prime it observes only *whether* a permutation has
a fixed point. Neither the number nor the fixed cosets are specified. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory Set Function Filter Topology LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers

variable {U : Subgroup GalQ}

theorem hits_conj (a x : GalQ) : Hits U (a * x * a⁻¹) ↔ Hits U x := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨a⁻¹ * d, by simpa only [mul_inv_rev,inv_inv,mul_assoc] using h⟩
  · rintro ⟨d,h⟩
    exact ⟨a * d, by simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h⟩

theorem hits_clopen (o : IsOpen (U : Set GalQ)) : IsClopen {x | Hits U x} := by
  have near (x : GalQ) : ∀ᶠ y in 𝓝 x, Hits U x ↔ Hits U y := by
    have k := ShtukaTheory.Galois.isOpen_normalCore o
    have n : (fun y => x⁻¹ * y) ⁻¹' (U.normalCore : Set GalQ) ∈ 𝓝 x :=
      (k.preimage (by fun_prop)).mem_nhds (by simp)
    filter_upwards [n] with y m
    exact hits_congr m
  constructor
  · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x m =>
      (near x).mono fun _ e => mt e.mpr m)
  · exact isOpen_iff_mem_nhds.mpr fun x m => (near x).mono fun _ e => e.mp m

variable {Z : Flow} {L : Lin} [World L] {Θ : Integers.Theta L}
  {N : Cover Θ Z} {γ δ : Z →ₜ* GalQ}

def OneWay (N : Cover Θ Z) (δ : Z →ₜ* GalQ) : Prop :=
  ∀ U : Subgroup GalQ, IsOpen (U : Set GalQ) →
    ∀ᶠ p : Nat.Primes in cofinite, ∃ z, IsFrobenius N p z ∧
      (Hits U (δ z) → ∃ σ, Motives.IsFrobenius p σ ∧ σ ∈ U)

variable [Integers.Large L]

theorem one_of_cover (k : CoversGal N δ) : OneWay N δ := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  intro U _
  exact .of_forall fun p => by
    obtain ⟨z,h,f⟩ := good_witness (matches_of_cover R k) p
    exact ⟨z,h,fun ⟨d,m⟩ => ⟨_, f.conj d⁻¹, by simpa only [inv_inv] using m⟩⟩

theorem frob_hit (N : Cover Θ Z) (δ : Z →ₜ* GalQ) (o : IsOpen (U : Set GalQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ z u, IsFrobenius N p z → IsFrobenius N p u →
      (Hits U (δ z) ↔ Hits U (δ u)) := by
  have op := ShtukaTheory.Galois.isOpen_normalCore o
  obtain ⟨Y, q, lie, ker⟩ := exists_lie_hom
    ((op.preimage δ.continuous).mem_nhds (x := 1) (by simp))
  filter_upwards [LanglandsGroupTheory.eventually_conj N q.toContinuousMonoidHom lie]
    with p h z u m n
  obtain ⟨a,e⟩ := h z u m n
  change q u = q (a * z * a⁻¹) at e
  have small := ker ((a * z * a⁻¹)⁻¹ * u) (by rw [map_mul, map_inv, e, inv_mul_cancel])
  change δ _ ∈ U.normalCore at small
  rw [map_mul, map_inv, map_mul, map_mul, map_inv] at small
  exact (hits_conj (δ a) (δ z)).symm.trans (hits_congr small)

theorem tests_of_one (k : CoversGal N γ) (h : OneWay N δ) :
    Tests γ.toMonoidHom δ.toMonoidHom := by
  intro U o
  let C := {w : GalQ × GalQ | Hits U w.2 → Hits U w.1}
  have cl : IsClosed C := by
    have c := hits_clopen o
    have e : C = {w | Hits U w.2}ᶜ ∪ {w | Hits U w.1} := by
      ext w
      exact imp_iff_not_or
    rw [e]
    exact (c.isOpen.preimage continuous_snd).isClosed_compl.union
      (c.isClosed.preimage continuous_fst)
  apply mem_of_frobenius N (γ.prod δ) cl
  have op := ShtukaTheory.Galois.isOpen_normalCore o
  have small : ∀ᶠ p : Nat.Primes in cofinite, Motives.inertia p ≤ U.normalCore :=
    Motives.eventually_primes_iff.mpr
      (Motives.eventually_inertia_subset (op.mem_nhds (one_mem _)))
  filter_upwards [h U o, frob_hit N δ o, k _ (op.mem_nhds (one_mem _)), small]
    with p ex eq ok un z hz
  change Hits U (δ z) → Hits U (γ z)
  intro m
  obtain ⟨u, hu, hu'⟩ := ex
  obtain ⟨σ, f, s⟩ := hu' ((eq z u hz hu).mp m)
  obtain ⟨τ, b, near⟩ := ok z hz
  obtain ⟨a, rel⟩ := f.exists_conj p.property b
  exact (hits_congr near).mp ((hits_congr (un rel.mem)).mp
    ((hits_conj a σ).mpr (hits_self s)))

/-- A one-sided, single-representative criterion for the original
Frobenius compatibility clause on a cover admitting a reference projection. -/
theorem one_iff (k : CoversGal N γ) : OneWay N δ ↔ CoversGal N δ := by
  exact ⟨fun h => (cover_projection_iff k).mpr
    (conjugator_of_tests (cover_onto k) (tests_of_one k h)), one_of_cover⟩

end ReturnComparison.Gaussian
