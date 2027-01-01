import Gaussian.SpanTests
import Gaussian.TrialDistance

/-! Passing from the zero costs of all tests to agreement of all
simple functions supported on finite places. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Places
open GaussianFoundations.Motives (ae_hasOrder)
open GaussianFoundations.Large (Same)
open ShtukaTheory ShtukaTheory.ModelOverPrimes Set Filter Topology MeasureTheory
namespace Independent
open Scalars
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {A C : Zones Ω}
    {V W : Ω.Div} {x : Qbar} {p : Nat.Primes}

open AbelianMotives.BaseExistence₄
variable {φ : AlgebraicPrime → ℝ}

omit [Sheaves Ω] [Places Ω] in
theorem simple_agree (e : ∀ t : Test, Same (t.div A) (t.div C))
    (k : AlgebraicPrime.Simple φ) (z : ∀ v : AlgebraicPrime, v.p = 0 → φ v = 0) :
    Same (A.div φ) (C.div φ) := by
  have step (S : Finset (ℕ × ℝ)) (p : ∀ s ∈ S, s.1.Prime) :
      AlgebraicPrime.Simple (∑ s ∈ S, cell φ s) ∧
      Same (A.div (∑ s ∈ S, cell φ s)) (C.div (∑ s ∈ S, cell φ s)) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,A.div_zero,C.div_zero]
      exact ⟨⟨AlgebraicPrime.locConst_const 0,∅,fun _ _ => rfl⟩,Same.refl _⟩
    | @insert s S h ih =>
      obtain ⟨l,b⟩ := ih fun t m => p t (Finset.mem_insert_of_mem m)
      let t : Test := ⟨⟨s.1,p _ (Finset.mem_insert_self ..)⟩,{u | φ u = s.2},k.loc.map (· = s.2)⟩
      have a := cell_simple k s
      rw [Finset.sum_insert h,A.div_add a l,C.div_add a l]
      refine ⟨simple_plus a l,Same.add ?_ b⟩
      unfold cell
      rw [A.div_smul _ (simple_oneOn _ t.loc),C.div_smul _ (simple_oneOn _ t.loc)]
      exact (e t).smul _
  obtain ⟨S,h,r⟩ := span_tests k z
  rw [r]
  exact (step S h).2

omit [Sheaves Ω] [Places Ω] in
theorem relabel_test (C : Zones Ω) (t : Test) (b : GalQ) :
    t.div (relabelZones (fun _ => b) C) = (t.move b).div C := by
  change C.div (oneOn t.p t.B ∘ relabel (fun _ => b)) = C.div (oneOn t.p (t.move b).B)
  apply congrArg C.div
  funext u
  let S := {v : AlgebraicPrime | v.p = t.p} ∩ t.B
  let D := {v : AlgebraicPrime | v.p = t.p} ∩ (t.move b).B
  change S.indicator (1 : AlgebraicPrime → ℝ) (b • u) = D.indicator 1 u
  have e : b • u ∈ S ↔ u ∈ D := Iff.rfl
  by_cases h : b • u ∈ S
  · rw [indicator_of_mem h,indicator_of_mem (e.mp h)]
    rfl
  rw [indicator_of_notMem h,indicator_of_notMem (mt e.mpr h)]

omit [Sheaves Ω] [Places Ω] in
theorem zero_tests (T : Trial A) {b : GalQ} (e : ∀ t, T.loss b t = 0) :
    ∀ t : Test, Same (t.div (zonesMap A T.f)) (t.div (relabelZones (fun _ => b) T.C)) := by
  intro t
  have l : ddeg (t.div (zonesMap A T.f)) = ddeg (t.div (relabelZones (fun _ => b) T.C)) := by
    unfold Test.div
    rw [Zones.divisorDegree_div _ (simple_oneOn _ t.loc),
      Zones.divisorDegree_div _ (simple_oneOn _ t.loc)]
  apply (shortfall_zero l).mp
  rw [relabel_test]
  exact e t

end Independent
end ReturnComparison.Gaussian
