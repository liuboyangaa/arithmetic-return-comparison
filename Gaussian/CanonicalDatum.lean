import Gaussian.LocalTransport
import Gaussian.UniqueOrientation

/-! The final interface is independent even of the choice of embeddings
used to express the finite readouts. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
open ReturnComparison.Gaussian.Parameters ShtukaTheory

variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    {F : Frames Z} {B : Frames Y}

variable {F' : Frames Z}

omit [IsTopologicalGroup Z] in
theorem res_eq (h : F.π = F'.π) (k : F.adic = F'.adic) (p : Nat.Primes) :
    res (F.emb p) = res (F'.emb p) := by
  ext1 w
  rw [← F.sees p w 1,← F'.sees p w 1,h,k]

theorem datum_eq (h : F.π = F'.π) (k : F.adic = F'.adic)
    (u : F.real = F'.real) (r : F.e = F'.e) : F.datum = F'.datum := by
  let A : Relates F F' :=
    { q := .refl _
      lies := fun x => by simp [h]
      r := fun _ => 1
      finite := fun p t => by simp [k]
      b := 1
      arch := fun t => by simp [u] }
  have s : (fun p => place (F.emb p)) = fun p => place (F'.emb p) := by
    funext p
    have a : padicMark (F.emb p) = padicMark (F'.emb p) := by simpa [A] using A.mark p
    ext x
    rw [mem_place,mem_place,← padic_abs,← padic_abs,a]
  have t : (fun p => decode (F.emb p)) = fun p => decode (F'.emb p) := by
    funext p
    simp only [decode,res_eq h k p]
  unfold Frames.datum
  congr 1
  all_goals try rw [h]
  all_goals try rw [u]
  all_goals try rw [k]
  all_goals try exact funext fun p => funext fun x => by rw [congrFun t p]

end Realization
end ReturnComparison.Gaussian
