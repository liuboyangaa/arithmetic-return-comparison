import Gaussian.WindowParity

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars Topology Corner
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

open Window
def bits (D : ℕ) : ℤ := if D % 2 = 0 then 1 else 0

theorem bit_sizes (a : ℕ → ℕ) : (integerDiag (bits ∘ a)).Admissible := by
  apply admissible
  refine ⟨fun D => isIntegral_intCast _,⟨⊥,inferInstance,fun D => intCast_mem _ _⟩,0,
    .of_forall fun D v _ => ?_⟩
  by_cases e : a D % 2 = 0 <;> simp [bits,e]

theorem on_even (M : Mx A) : (even.rule M).op (integerDiag bits) = 1 := by
  rw [integerDiag,even.op_diag M (fun D => (bits D : Qbar)) (bit_sizes even.read)]
  have h : ((fun D => (bits D : Qbar)) ∘ even.read) = 1 := by
    funext D
    simp [bits,even_mod]
  rw [h,show diag 1 = 1 by funext D; simp [diag], M.op_one]

theorem off_odd (M : Mx A) : (odd.rule M).op (integerDiag bits) = 0 := by
  rw [integerDiag,odd.op_diag M (fun D => (bits D : Qbar)) (bit_sizes odd.read)]
  refine (M.op_congr (bit_sizes odd.read) (b := diag 0) ?_).trans ?_
  · filter_upwards [eventually_gt_atTop 0] with D p
    simp [integerDiag,diag,bits,odd_mod p]
  · exact congrArg Subtype.val (map_zero (rep M))

theorem parity_blocks (M : Mx A) (N : Mx B) :
    ¬ shared (even.rule M) (odd.rule N) {bits} := by
  rintro ⟨u,_,d,k⟩
  have e := k bits (Finset.mem_singleton_self _)
  rw [on_even,off_odd,zero_mul,mul_one] at e
  exact d e.symm

end ScalarActions
end ReturnComparison.Gaussian
