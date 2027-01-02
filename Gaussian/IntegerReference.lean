import Gaussian.IntegerTrials

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open AbelianMotives AbelianMotives.BaseExistence₄ Independent
open GaussianFoundations.Large (Same)
open Grand (Arith)
variable {M : Mx A} {N : Mx B}

theorem same_primes {σ : GalQ} (k : Aligned M N σ) (p : Nat.Primes) :
    Same (A.primes.div p) (B.primes.div p) := by
  obtain ⟨x,t,n,l,h,e⟩ := rational_probe (.inr p.property)
  have a := distortion_abs M N σ n
  rw [k x n,mul_zero,difference,h] at a
  have j := rational_lower A B n true l e
  rw [full_profile,a] at j
  apply (shortfall_zero ((A.primes.divisorDegree_div p).trans
    (B.primes.divisorDegree_div p).symm)).mp
  exact (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right j l) zero_lt_two).antisymm
    (shortfall_nonneg ..)

theorem from_reference (B : Base) (e : Ext B.L L) (G : Arith L) {C : Zones L} {T : Mx C}
    (r : Fits G.W C) {σ : GalQ} (d : Aligned (matrixRuleMap B.mx e) T σ) :
    ExactBase B ∧ RationalFrame B.zones := by
  have := B.ground.large
  let Y : Trial B.zones := ⟨L,e,G,C,r,.of_forall (same_primes d)⟩
  refine ⟨?_,frame_iff.mpr ⟨Y⟩⟩
  by_contra k
  obtain ⟨x,ε,n,p,f⟩ := matrix_gap B.spread B.tied k
  have j := f Y B.mx T σ 1
  rw [pow_one,Nat.cast_one,one_mul] at j
  exact p.not_ge (j.trans_eq (d x n))

theorem integer_reference (B : Base) (e : Ext B.L L) (G : Arith L) {C : Zones L} {T : Mx C}
    (r : Fits G.W C) (h : Overlap (matrixRuleMap B.mx e) T) :
    ExactBase B ∧ RationalFrame B.zones := by
  obtain ⟨_,d⟩ := align h
  exact from_reference B e G r d

end ScalarActions
end ReturnComparison.Gaussian
