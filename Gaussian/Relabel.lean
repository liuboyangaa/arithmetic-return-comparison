import Gaussian.Base

/-! Relabel at each rational prime separately. These transformations
act on the original Zones and preserve the original Tied relation for
a suitable family of conjugators. They do not transport the extra
ultramatrix realization in an AbelianMotives.Base. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory
open GaussianFoundations
open GaussianFoundations.Integers (placesOver)

variable {L : Lin} [World L] {a : ℕ → GalQ} {A : Zones L}
  {f : AlgebraicPrime → ℝ}

def relabel (a : ℕ → GalQ) (u : AlgebraicPrime) : AlgebraicPrime := a u.p • u

theorem relabel_simple (a : ℕ → GalQ) (h : AlgebraicPrime.Simple f) :
    AlgebraicPrime.Simple (f ∘ relabel a) := by
  obtain ⟨⟨U, m⟩, s, k⟩ := h
  refine ⟨⟨⟨U.toSubgroup.normalCore, ShtukaTheory.Galois.isOpen_normalCore U.isOpen⟩,
    fun g hg v => ?_⟩, s, fun v hv => k _ hv⟩
  change f (a v.p • g • v) = f (a v.p • v)
  simpa only [mul_smul, inv_smul_smul] using m _ (hg (a v.p)) (a v.p • v)

theorem relabel_integral (a : ℕ → GalQ) (h : AlgebraicPrime.Simple f) :
    (∫ v, f (relabel a v)) = ∫ v, f v := by
  classical
  obtain ⟨s, k⟩ := h.supp
  let t := s.filter fun p => p = 0 ∨ p.Prime
  have ht (p) (hp : p ∈ t) := (Finset.mem_filter.mp hp).2
  have zero (v : AlgebraicPrime) (hv : v.p ∉ t) : f v = 0 :=
    k v (fun m => hv (Finset.mem_filter.mpr ⟨m, v.zero_or_prime⟩))
  refine ((relabel_simple a h).loc.integral_eq_sum ht
    (fun v hv => zero (relabel a v) hv)).trans ?_
  rw [h.loc.integral_eq_sum ht zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  let w := AlgebraicPrime.base p
  change (∫ g : GalQ, f (a w.p • g • w) ∂haar) = ∫ g : GalQ, f (g • w) ∂haar
  simp only [← mul_smul]
  exact integral_mul_left_eq_self (fun g : GalQ => f (g • w)) _

def relabelZones (a : ℕ → GalQ) (A : Zones L) : Zones L where
  div f := A.div (f ∘ relabel a)
  div_add h k := A.div_add (relabel_simple a h) (relabel_simple a k)
  div_smul r _ h := A.div_smul r (relabel_simple a h)
  div_inf h k := A.div_inf (relabel_simple a h) (relabel_simple a k)
  divisorDegree_div h := (A.divisorDegree_div (relabel_simple a h)).trans (relabel_integral a h)

theorem relabel_primes (a : ℕ → GalQ) (A : Zones L) :
    (relabelZones a A).primes = A.primes := by
  rfl

variable [Sheaves L] [Places L] {x : L.Place} {v : AlgebraicPrime}

theorem relabel_selects (a : ℕ → GalQ) (sel : A.Selects x v) :
    (relabelZones a A).Selects x (relabel a v) := by
  obtain ⟨t, pt, s⟩ := sel
  exact ⟨t, pt, fun f h n => s _ (relabel_simple a h) (fun w => n (relabel a w))⟩

theorem relabel_mark (a : ℕ → GalQ) (A : Zones L) (p : Nat.Primes) :
    ∀ᵐ x ∂placesOver A.primes p, mark (relabelZones a A) p x = a p • mark A p x := by
  have s := ae_mark (relabelZones a A) p
  rw [relabel_primes] at s
  filter_upwards [ae_mark A p, s] with y t k
  have e := ((k _).mp (relabel_selects a ((t _).mpr rfl))).symm
  simpa only [relabel, mark_prime] using e

theorem relabel_tied {Z : Flow} {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
    (h : Tied A c γ) (ha : ∀ p : Nat.Primes, 5 ≤ p.val → a p ∈ Motives.inertia p) :
    Tied (relabelZones a A) c γ := by
  refine ⟨h.isMatch, h.surjective, fun p b => by rw [relabel_primes]; exact h.ord_eq p b,
    fun p b => ?_⟩
  rw [relabel_primes]
  filter_upwards [ae_mark A p, h.frob p b] with y sel k v hv z mz step
  have at_y := (sel _).mpr rfl
  obtain ⟨σ, hσ, rel⟩ := k _ at_y z mz step
  have e : v = a p • mark A p y := by
    simpa only [relabel, mark_prime] using hv.unique (relabel_selects a at_y)
  refine ⟨_, e.symm ▸ hσ.conj (a p), ?_⟩
  let q := QuotientGroup.mk' (Motives.inertia p)
  have zero : q (a p) = 1 := (QuotientGroup.eq_one_iff _).mpr (ha p b)
  have id : q (σ⁻¹ * γ z) = 1 := (QuotientGroup.eq_one_iff _).mpr rel
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, zero, inv_one, one_mul, mul_one]
  simpa only [map_mul, map_inv] using id

end ReturnComparison.Gaussian
