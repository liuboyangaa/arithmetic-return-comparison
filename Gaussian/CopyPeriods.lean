import Gaussian.CopyLaw

/-! Transfer the compact hitting test on one allowed subspace to a subspace
in the original cover. The witness may depend on both the test and the compact. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set BoundedContinuousFunction
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Lin.Sub GaussianFoundations.Places
open GaussianFoundations.Motives.GaloisCurveConstruction
open scoped ENNReal

namespace Transfer
variable {Λ Ω : Lin} [World Λ] [World Ω] [Integers.Large Λ] [Sheaves Λ] [Places Λ] [Sheaves Ω] [Places Ω]
  {ι κ T : Type} [Finite ι] [Finite κ] {P : Set Site}
  (D : PrimeDivisors Λ Nat.Primes) (p : Nat.Primes)
  {Z : Flow} {Θ : Theta Λ} {N : Cover Θ Z} (R : Realisation N Ω) {S : Set Z}

theorem compact_copy (s : IsCompact S) {X : Ω.Sub ι} (m : R.curve.Alg X) :
    ∃ Y : Λ.Sub ι, N.field Y ∧
      placesOver (R.ext.weak.primes D) p
        {u | ¬∃ z ∈ S, val u (R.curve.tr z X) = val u X} =
      placesOver (R.ext.weak.primes D) p
        {u | ¬∃ z ∈ S, val u (R.ext (N.act z Y)) = val u (R.ext Y)} := by
  obtain ⟨T, sub, count, d⟩ := s.isSeparable.exists_countable_dense_subset
  have := count.to_subtype
  have := R.ext.neBot_copies R.keeps R.swaps
  have f : ∀ᶠ c : Copy Ω Λ in R.ext.copies, N.field (c X) := R.alg_le_above m
  obtain ⟨c,l,b,r⟩ := ((copy_law R.ext D p (fun a : T => R.curve.tr a X) (fun _ => X)).and
    (f.and (eventually_countable_forall.mpr fun a : T => R.eventually_tr m a))).exists
  refine ⟨c X,b,?_⟩
  have e {β : Type} [MetricSpace β] {g : Z → β} (k : Continuous g) y :
      (∀ n : ℕ, ∃ a : T, dist (g a) y < 1 / (n + 1)) ↔ ∃ u ∈ S, g u = y := by
    have : closure (g '' T) = g '' S :=
      (closure_minimal (image_mono sub) (s.image k).isClosed).antisymm
        ((image_mono d).trans (image_closure_subset_closure_image k))
    rw [← mem_image, ← this, image_eq_range, Metric.mem_closure_range_iff_nat]
    simp only [dist_comm]
  have law := l {f | ¬∀ n : ℕ, ∃ a, f a < 1 / (n + 1)}
    (measurableSet_setOfPred.2 (by fun_prop))
  simp_rw [r] at law
  refine Eq.trans ?_ (placesOver_exists_ext R.ext.weak D p s (N.act.continuous b) (c X)).symm
  convert law.symm using 4
  · exact (e ((val _).continuous.comp (R.curve.continuous_tr X)) _).symm.not
  · exact (e ((val _).continuous.comp (N.act.continuous b)) _).symm.not

end Transfer

end ReturnComparison.Gaussian
