import Gaussian.CopyMoments

/-! Simultaneous equality of Borel laws for a countable collection
of evaluated distances under sufficiently rich partial copies. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set BoundedContinuousFunction
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Lin.Sub GaussianFoundations.Places
open GaussianFoundations.Motives.GaloisCurveConstruction
open scoped ENNReal

namespace Transfer
variable {Λ Ω : Lin} [World Λ] [World Ω] [Sheaves Λ] [Places Λ] [Sheaves Ω] [Places Ω]
  {ι κ T : Type} [Finite ι] [Finite κ] {P : Set Site}
  (φ : Ext Λ Ω) (D : PrimeDivisors Λ Nat.Primes) (p : Nat.Primes)

theorem sample_law [Countable T] (X Y : T → Ω.Sub ι) :
    ∀ᶠ c : Copy Ω Λ in φ.copies, (placesOver D p).map
      (samples (fun t => c (X t)) (fun t => c (Y t))) =
        (placesOver (φ.weak.primes D) p).map (samples X Y) := by
  filter_upwards [eventually_countable_forall.mpr (eventual_moment φ D p X Y)] with c h
  let x (t : T) : (T → Icc (0 : ℝ) (Nat.card ι)) →ᵇ ℝ :=
    mkOfCompact ⟨fun f => f t, by fun_prop⟩
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := ⟨Algebra.adjoin ℝ (range x),fun f => f⟩) (fun f g d => ?_) fun f m => ?_
  · obtain ⟨t,b⟩ := Function.ne_iff.mp d
    exact ⟨_,⟨_,⟨_,Algebra.subset_adjoin ⟨t,rfl⟩,rfl⟩,rfl⟩,Subtype.val_injective.ne b⟩
  replace m := (Algebra.adjoin_eq_span ℝ _).le m
  induction m using Submodule.span_induction with
  | zero => simp
  | add f g _ _ a b => simp [integral_add (f.integrable _) (g.integrable _),a,b]
  | smul t f _ a => simp [integral_const_mul,a]
  | mem f k =>
    obtain ⟨l,e⟩ : ∃ l : List T, ∀ u, f u = moment l u := by
      induction k using Submonoid.closure_induction with
      | mem _ b => obtain ⟨t,rfl⟩ := b; exact ⟨[t],fun _ => (mul_one _).symm⟩
      | one => exact ⟨[],fun _ => rfl⟩
      | mul _ _ _ _ a b =>
        obtain ⟨l,s⟩ := a
        obtain ⟨r,t⟩ := b
        exact ⟨l ++ r,fun _ => by simp [s,t,moment]⟩
    rw [integral_map (measurable_samples ..).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map (measurable_samples ..).aemeasurable f.continuous.aestronglyMeasurable]
    simp_rw [e]
    exact h l

theorem copy_law [Countable T] (X Y : T → Ω.Sub ι) :
    ∀ᶠ c : Copy Ω Λ in φ.copies, ∀ U : Set (T → ℝ), MeasurableSet U →
      placesOver D p {v | (fun t => dist (val v (c (X t))) (val v (c (Y t)))) ∈ U} =
      placesOver (φ.weak.primes D) p {u | (fun t => dist (val u (X t)) (val u (Y t))) ∈ U} := by
  filter_upwards [sample_law φ D p X Y,
    eventually_countable_forall.mpr fun t => φ.eventually_dom (X t),
    eventually_countable_forall.mpr fun t => φ.eventually_dom (Y t)] with c h s r U u
  let F := fun (f : T → Icc (0 : ℝ) (Nat.card ι)) t => rk (X t) + rk (Y t) - 2 * (f t).val
  have m : MeasurableSet (F ⁻¹' U) := u.preimage (by unfold F; fun_prop)
  have e := congrArg (fun μ : Measure (T → Icc (0 : ℝ) (Nat.card ι)) => μ (F ⁻¹' U)) h
  simp only [Measure.map_apply (measurable_samples ..) m] at e
  simpa [preimage,F,samples,rank_dist,mul_div_cancel₀,c.emb.rk_eq (s _),
    c.emb.rk_eq (r _)] using e

end Transfer

end ReturnComparison.Gaussian
