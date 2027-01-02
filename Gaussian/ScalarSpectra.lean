import Gaussian.ScalarIterate

noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter Scalars
open scoped Classical
namespace ScalarActions
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit}
    {U V W : L.Div} {x y : Qbar} {a b : ℕ → Qbar}

theorem no_distortion (M : Mx A) (N : Mx B) (n : x ≠ 0) (k : y ≠ 0)
    (w : f ∈ bounded L) (u : f ≠ 0) (e : N.op (scalar y) * f = f * M.op (scalar x)) :
    distortion M N x y = 0 := by
  obtain ⟨D,h⟩ := w
  obtain ⟨_,d,_,m⟩ := scalar_measures M n
  obtain ⟨_,_,l,_⟩ := scalar_measures N k
  have q : N.op (scalar y) * f * M.op (scalar x⁻¹) = f := by
    rw [e,mul_assoc,d,mul_one]
  rw [distortion_eq M N n k]
  simpa only [← sub_eq_add_neg,neg_sub] using unbounded_shift l m h q u

end ScalarActions
end ReturnComparison.Gaussian
