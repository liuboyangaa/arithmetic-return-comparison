import Gaussian.ParityActions

/-! An obstruction tied to chosen operators can survive every common
extension, even for a single marking. Resampling removes this one. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars Topology Corner
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open Window AbelianMotives.BaseExistence₄

theorem parity_extension (M : Mx A) (N : Mx B) :
    ¬ Overlap (even.rule M) (odd.rule N) := by
  intro h
  obtain ⟨P,_,e,j⟩ := h {bits} (by
    intro t b
    obtain rfl := Finset.mem_singleton.mp b
    exact bit_sizes id)
  exact parity_blocks (matrixRuleMap M e) (matrixRuleMap N e) j

theorem presentation_gap (M : Mx A) :
    ∃ N T : Mx A, (∀ x : Qbar, x ≠ 0 → distortion N T x x = 0) ∧
      ¬ Overlap N T ∧ Overlap (odd.rule N) T := by
  let N := even.rule M
  let T := odd.rule N
  refine ⟨N,T,fun x n => ?_,parity_extension M N,overlap_of_agreement fun _ _ => rfl⟩
  rw [distortion_eq _ _ n n,sub_self,sup_idem,map_zero]

end ScalarActions
end ReturnComparison.Gaussian
