import Gaussian.Shortfall

/-! The weight used for the lower observation need not arise from
the auxiliary matrix system. Only the latter sees the upper marking. -/
noncomputable section
namespace ReturnComparison.Gaussian
open AbelianMotives AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives
open GaussianFoundations.Integers (Cover Realisation placesOver)
open MeasureTheory Filter LanglandsGroupTheory Topology
open ShtukaTheory.ModelOverPrimes
open Grand (Arith thetaCode matrices)
open Maass RankTwoForms.Planes
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Galois
open GaussianFoundations.Integers.Absolute
namespace Independent
variable {L Ω : Lin} [World L] [World Ω] {Z Y : Flow} {Θ : Integers.Theta L}
    {N : Cover Θ Z} {φ : Ext L Ω} {J : Cover (Θ.map φ.weak) Y}
    {γ : Z →ₜ* ShtukaTheory.GalQ}

open Set
variable [Sheaves Ω] [Places Ω] [Integers.Large L] [Sheaves L] [Places L]
    {R : Realisation N Ω} {P : Lin} [World P] [Sheaves P] [Places P]
    {f : Ext Ω P} {K : Cover (Θ.map (f.comp R.ext).weak) Y} {q : Y →ₜ* Z}


open GaussianFoundations.Large (Same)
variable {A : Zones Ω}


open ShtukaTheory (AlgebraicPrime)
open scoped ENNReal
variable {p : Nat.Primes} {B : Set AlgebraicPrime} {C : Zones P}

omit [Integers.Large L] [Sheaves L] [Places L] in
theorem marked_test (i : Contains (f.comp R.ext) N K)
    (a : ∀ y, LiesAbove (f.comp R.ext) N K y (q y))
    (l : ShtukaTheory.AlgebraicPrime.LocConst (· ∈ B))
    (j : ∀ᵐ v ∂placesOver C.primes p, ∃ y ∈ K.act.periods v,
      Y.pos y = Real.log p ∧ (mark C p v).IsFrob (γ (q y))) :
    ∀ᵐ v, 0 < cut C p B v →
      ∃ z ∈ markedBand γ p B, fixes (f.comp R.ext) N v z := by
  rw [Values.ae_placesOver] at j
  filter_upwards [cut_eq C p l,j] with v b k h
  rw [b] at h
  have m : mark C p v ∈ B := by
    by_contra t
    rw [indicator_of_notMem (show v ∉ mark C p ⁻¹' B from t)] at h
    exact lt_irrefl _ h
  rw [indicator_of_mem (show v ∈ mark C p ⁻¹' B from m)] at h
  obtain ⟨y,r,u,t⟩ := k h
  exact ⟨_,⟨(a y).1.trans u,_,frob_marks (mark_prime _ _ _) t,m⟩,fixes_above i a r⟩


variable [Integers.Large P] {Ψ : Integers.Theta P} {M : Cover Ψ (.prod GalQ)}

theorem joint_bound (f : Ext Ω P)
    (d : SameField (Θ.map (f.comp R.ext).weak) Ψ)
    (w : ∀ p, Same (Ψ.primes.div p) ((f.comp R.ext).weak.primes Θ.primes |>.div p))
    (r : Periods Ψ) (s : Spread Θ Θ.primes)
    (h : Conductors.Matches γ R.curve) (m : TrueFrobenius M)
    (v : ∀ p, Same (Ψ.primes.div p) (C.primes.div p)) (sel : ∀ p, SelectsOn C M p) :
    ∃ a : GalQ, ∀ p : Nat.Primes, ∀ B : Set AlgebraicPrime, AlgebraicPrime.LocConst (· ∈ B) →
      ∀ (D : PrimeDivisors Ω Nat.Primes) (V : Ω.Div), 0 ≤ V → V ≤ D.div p →
        weight V (misses R.ext N (markedBand (Scalars.twisted γ a) p B)) ≤
          ENNReal.ofReal (shortfall (f.div V) (C.div (oneOn p B))) := by
  obtain ⟨V,U,k⟩ := CountablyMany.exists_absolute Ψ
  have i := absolute_contains (swap_absolute d.symm k) N
  obtain ⟨b,e⟩ := continuous_above i
  obtain ⟨t,u,l⟩ := true_readout k m
  have z := readout_after i e s h (swap_steps d.symm r w U)
  obtain ⟨a,g,_⟩ := (cover_projection_iff z).mp (swap_readout d.symm l)
  have j (v : V) : Flow.snd GalQ (t v) = Scalars.twisted γ a (b v) :=
    eq_mul_inv_iff_mul_eq.mpr (g v)
  refine ⟨a,fun p B c D W n o => ?_⟩
  refine (weighted_miss_le D p n o f (marked_compact _ _ c)).trans ?_
  apply weight_bound (f.div_nonneg n) (C.div_nonneg (simple_oneOn p c) (oneOn_nonneg _ _))
  suffices x : ∀ᵐ u, 0 < cut C p B u →
      ∃ z ∈ markedBand (Scalars.twisted γ a) p B, fixes (f.comp R.ext) N u z by
    exact x.mono fun _ y t r => r (y t)
  apply marked_test i e c
  have step := lift_steps r U p
  rw [same_law (v p)] at step
  filter_upwards [step,sel p] with x ⟨y,c,n⟩ f'
  exact ⟨y,c,n,j y ▸ f' _ (u.period c) ((t.pos_hom y).trans n)⟩

end Independent
end ReturnComparison.Gaussian
