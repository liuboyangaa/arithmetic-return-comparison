import Gaussian.IntegerSamples
import Gaussian.SingleGap

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open NumberField
variable {M : Mx A} {N : Mx B} {s : Finset (ℕ → ℤ)}

theorem integral_comparison {z : 𝓞 Qbar} (n : z.val ≠ 0)
    (k : Packet z s) (h : shared M N s) :
    ∃ σ : GalQ, distortion M N z.val (σ z.val) = 0 := by
  obtain ⟨σ,v,d,j,t⟩ := root_intertwines k h
  exact ⟨σ,no_distortion M N n ((map_ne_zero_iff σ σ.injective).mpr n) d j t⟩

theorem clear_denominator {m : ℤ} (n : x ≠ 0) (l : m ≠ 0) (σ : GalQ)
    (h : distortion M N (m • x) (σ (m • x)) = 0)
    (k : distortion M N (m : Qbar) (m : Qbar) = 0) :
    distortion M N x (σ x) = 0 := by
  have j : (m : Qbar) ≠ 0 := by exact_mod_cast l
  have z := of_quotient (M := M) (N := N) (a := σ) n
    (inv_ne_zero j)
  have e : x * ((m : Qbar)⁻¹)⁻¹ = m • x := by rw [inv_inv,zsmul_eq_mul,mul_comm]
  rw [e] at z
  rw [z h,height_inv M N σ j,map_intCast]
  exact k

theorem tests_for (n : x ≠ 0) :
    ∃ s : Finset (ℕ → ℤ), (∀ t ∈ s, (integerDiag t).Admissible) ∧
      ∀ {L : Lin} [World L] {A B : Zones L} {M : Mx A} {N : Mx B}, shared M N s →
        ∃ σ : GalQ, distortion M N x (σ x) = 0 := by
  obtain ⟨m,l,i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  let z : 𝓞 Qbar := ⟨_,i⟩
  let w : 𝓞 Qbar := ⟨(m : Qbar),isIntegral_intCast m⟩
  have p : w.val ≠ 0 := by change (m : Qbar) ≠ 0;exact_mod_cast l
  have q : z.val ≠ 0 := by
    change m • x ≠ 0
    rw [zsmul_eq_mul]
    exact mul_ne_zero p n
  obtain ⟨s,h⟩ := packet_exists z
  obtain ⟨t,k⟩ := packet_exists w
  refine ⟨s ∪ t,fun a ha => (Finset.mem_union.mp ha).elim (h.1 a) (k.1 a),?_⟩
  rintro L _ A B M N ⟨u,r,d,g⟩
  obtain ⟨σ,b⟩ := integral_comparison (M := M) (N := N) q h
    ⟨u,r,d,fun a e => g a (Finset.mem_union_left _ e)⟩
  obtain ⟨τ,c⟩ := integral_comparison (M := M) (N := N) p k
    ⟨u,r,d,fun a e => g a (Finset.mem_union_right _ e)⟩
  change distortion M N (m : Qbar) (τ (m : Qbar)) = 0 at c
  rw [map_intCast] at c
  exact ⟨σ,clear_denominator n l σ b c⟩

end ScalarActions
end ReturnComparison.Gaussian
