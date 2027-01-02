import Gaussian.CyclicTime


noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum WeilDescent WeilDescent.Native
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]


open Twisted
variable {e : Matching D D' baseQ} {x : RationalGroup D} {y : RationalGroup D'}

theorem time_value (l : CompleteTests D') (a : Parameters.Preserves e)
    (t : baseTime S x = baseTime T y) (u : positive Time) :
    (pullChar (baseTime S) u).val x = (e (pullChar (baseTime S) u)).val y := by
  have b : e (pullChar (baseTime S) u) = pullChar (baseTime T) u := by
    apply l.1
    rw [a _,recordings_eq]
    exact Eventually.of_forall fun p s _ => congrArg u.val (same_time S T s)
  rw [b]
  exact congrArg u.val t

theorem compact_value (h : CompleteTests D) (l : CompleteTests D') (a : Parameters.Preserves e)
    (r : tables S ⊆ tables T)
    (t : Rel S.frobenius T.frobenius (basePart S x) (basePart T y)) (χ : positive A) :
    (pullChar (basePart S) χ).val x = (e (pullChar (basePart S) χ)).val y := by
  have u := positive_iff.mpr χ.property
  obtain ⟨g,v,b⟩ := r ⟨χ.val,u,rfl⟩
  let ξ : positive B := ⟨g,positive_iff.mp v⟩
  have q : e (pullChar (basePart S) χ) = pullChar (basePart T) ξ := by
    apply l.1
    rw [a _]
    exact b.symm
  rw [q]
  have z := t _ _ u v (test_table S T h l u v b.symm) 1
  rw [pow_one,pow_one] at z
  exact z

theorem label_value (h : CompleteTests D) (l : CompleteTests D') (a : Parameters.Preserves e)
    (r : tables S ⊆ tables T) (t : baseTime S x = baseTime T y)
    (k : Rel S.frobenius T.frobenius (basePart S x) (basePart T y))
    (χ : positive (RationalGroup D)) : χ.val x = (e χ).val y := by
  refine atom_induction (fun u => u.val x = (e u).val y) ?_ ?_ ?_ χ
  · rw [map_zero]; rfl
  · intro u m
    obtain ⟨n,ρ,rfl⟩ := exists_rep u
    rw [time_split S ρ m,map_mul]
    exact congrArg₂ (· * ·) (time_value S T l a t _) (compact_value S T h l a r k _)
  · intro u v b d
    rw [map_add]
    exact congrArg₂ (· + ·) b d

end CyclicLift
end ReturnComparison.Gaussian
