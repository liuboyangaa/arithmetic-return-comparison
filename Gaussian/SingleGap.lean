import Gaussian.CompressHeight

/-! Each scalar may be matched to an independently chosen conjugate.
This already forces a single alignment working on the full closure. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable {x y : Qbar} {a : GalQ} {M : Mx A} {N : Mx B}

open Set

def SeparateTests (M : Mx A) (N : Mx B) : Prop :=
  ∀ x : Qbar, x ≠ 0 → ∃ a : GalQ, distortion M N x (a x) = 0

theorem simultaneous_height :
    SeparateTests M N ↔ ∃ a : GalQ, Aligned M N a := by
  refine ⟨fun h => ?_,fun ⟨a,e⟩ x n => ⟨a,e x n⟩⟩
  let C (x : Qbarˣ) := {a : GalQ | distortion M N x (a x) = 0}
  have cl (x) : IsClosed (C x) := (height_locally_constant M N _).isClosed_fiber 0
  have d : Directed (· ≥ ·) C := by
    intro x y
    obtain ⟨z,n,k⟩ := compress M N x.ne_zero y.ne_zero
    exact ⟨Units.mk0 z n,fun _ t => (k _ t).1,fun _ t => (k _ t).2⟩
  have meet (s : Finset Qbarˣ) : (univ ∩ ⋂ x ∈ s, C x).Nonempty := by
    obtain ⟨z,l⟩ := d.finset_le s
    obtain ⟨a,e⟩ := h _ z.ne_zero
    exact ⟨a,mem_univ _,mem_iInter.mpr fun x => mem_iInter.mpr fun i => l x i e⟩
  obtain ⟨a,_,r⟩ := isCompact_univ.inter_iInter_nonempty C cl meet
  exact ⟨a,fun x n => mem_iInter.mp r (Units.mk0 x n)⟩

theorem single_gap (no : ¬ ∃ a : GalQ, Aligned M N a) :
    ∃ (x : Qbar) (ε : ℝ), x ≠ 0 ∧ 0 < ε ∧ ∀ (a : GalQ) (m : ℕ),
      m * ε ≤ distortion M N (x^m) (a (x^m)) := by
  rw [← simultaneous_height,SeparateTests] at no
  push Not at no
  obtain ⟨x,n,k⟩ := no
  obtain ⟨a,_,l⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (height_locally_constant M N x).continuous.continuousOn
  refine ⟨x,_,n,(nonneg M N n ((map_ne_zero_iff a a.injective).mpr n)).lt_of_ne
    (k a).symm,fun g m => ?_⟩
  rw [height_pow _ _ _ n]
  exact mul_le_mul_of_nonneg_left (l (mem_univ g)) (Nat.cast_nonneg _)

end Scalars
end ReturnComparison.Gaussian
