import Gaussian.IntegerReference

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
open Grand (Arith)
open LanglandsGroupTheory

theorem one_nonzero (L : Lin) [World L] : (1 : L.Map Unit Unit) ≠ 0 := by
  intro h
  have e := congrArg (fun f : L.Map Unit Unit => rk (f.image ⊤)) h
  simp at e

theorem shared_of_agreement {M : Mx A} {N : Mx B} {s : Finset (ℕ → ℤ)}
    (h : ∀ t ∈ s, N.op (integerDiag t) = M.op (integerDiag t)) :
    shared M N s := by
  refine ⟨1,(bounded L).one_mem,one_nonzero L,fun t i => ?_⟩
  rw [mul_one,one_mul,h t i]

theorem overlap_of_agreement {M : Mx A} {N : Mx B}
    (h : ∀ t, (integerDiag t).Admissible →
      N.op (integerDiag t) = M.op (integerDiag t)) :
    Overlap M N := by
  intro s a
  refine ⟨L,_,Ext.id L,shared_of_agreement fun t i => ?_⟩
  exact congrArg (Ext.id L).onMap (h t (a t i))

theorem absolute_test :
    ∃ B : Base, IsAbsolute B.E.toCover ∧
      ∃ (G : Arith B.L), Fits G.W B.zones ∧ Overlap B.mx B.mx ∧
        ∀ (A : Zones B.L) (M : Mx A), Tied A B.R.curve B.E.galois →
          Overlap B.mx M → SameReadings B.zones A 1 ∧ Accurate B.E.galois B.R A := by
  obtain ⟨B,d,t,G,k⟩ := absolute_arithmetic
  exact ⟨B,d,G,k.1,overlap_of_agreement (fun _ _ => rfl),fun _ _ h n => exact_transfer t n h⟩

end ScalarActions
end ReturnComparison.Gaussian
