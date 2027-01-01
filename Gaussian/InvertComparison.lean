import Gaussian.InheritComponents

/-! Reverse a comparison before using the target field labels.
The finite Lie test is transported along the inverse. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

theorem invert_preservation {w : B ≃ₜ* A}
    (r : CentralKernel.Preserves T.frobenius S.frobenius T.γ S.γ w) :
    CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w.symm := by
  refine ⟨fun x => ?_,fun H _ _ _ _ π => ?_⟩
  · rw [r.1,w.apply_symm_apply]
  · let q := π.comp (w.symm : A →ₜ* B)
    filter_upwards [r.2 _ q] with p k a b g u v t
    subst g
    obtain ⟨y,m⟩ := k b a _ v u rfl
    change π (w.symm (w b)) = π (w.symm (y*a*y⁻¹)) at m
    rw [w.symm_apply_apply,map_mul w.symm,map_mul w.symm,map_inv w.symm] at m
    refine ⟨(w.symm y)⁻¹,?_⟩
    rw [inv_inv,map_mul,map_mul,m,← map_mul,← map_mul]
    congr 1
    group

open OpenGroups
theorem one_side_compact (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (o : GeneralLinearForms.Unique.Over T.γ) (t : Types B) (y : Hilbert B)
    (j : CentralKernel.Separated (Der B)) (a : DensePlaces S) (b : DensePlaces T)
    (r : tables S = tables T) :
    ∃ w : A ≃ₜ* B, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w := by
  have p := inherit_components S T h l ((alike_iff S T h l).mpr ⟨a,b,r⟩) o
  have m := isogeny_tables T S l h o p b a r.symm t y
  have n := CentralKernel.separated_of_kernel (m.1.mp (CentralKernel.kernel_bot j))
  obtain ⟨w,s,_⟩ := CentralKernel.lift m n
  exact ⟨w.symm,invert_preservation S T s⟩

end WeilDescent
end ReturnComparison.Gaussian
