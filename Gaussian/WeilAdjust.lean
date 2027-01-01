import Gaussian.WeilLinked

/-! Correct a compact comparison by an inner automorphism,
while preserving the individual Lie quotient tests. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}
open GeneralLinearForms.Unique (Isogenous componentMapKernel Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

def adjust (e : A ≃ₜ* B) (g : A) : A ≃ₜ* B :=
  ContinuousMulEquiv.trans
    ⟨MulAut.conj g,continuous_const.mul continuous_id |>.mul continuous_const,
      continuous_const.mul continuous_id |>.mul continuous_const⟩ e

omit [IsTopologicalGroup B] in
theorem adjust_apply (e : A ≃ₜ* B) (g x : A) : adjust e g x = e (g*x*g⁻¹) := rfl

variable {D D' : LocalLanglandsTheory.Datum}
  {S : Parameters.Clock D A} {T : Parameters.Clock D' B} {w : A ≃ₜ* B}

omit [IsTopologicalGroup B] in
theorem preserves_adjust (s : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    {g : A} (m : S.γ g = 1) :
    CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ (adjust w g) := by
  constructor
  · intro x
    rw [adjust_apply,← s.1,map_mul,map_mul,map_inv,m,one_mul,inv_one,mul_one]
  · intro H _ _ _ _ ρ
    filter_upwards [s.2 H ρ] with p a x y z b d t
    obtain ⟨u,r⟩ := a x y _ b d rfl
    refine ⟨w g * u,?_⟩
    rw [← t,adjust_apply, map_mul w, map_mul w,map_inv w,
      show w g*u*y*(w g*u)⁻¹ = w g*(u*y*u⁻¹)*(w g)⁻¹ by group,
      map_mul ρ,map_mul ρ,r,← map_mul,← map_mul]

omit [IsTopologicalGroup B] in
theorem lift_adjust (S : Parameters.Clock D A) (T : Parameters.Clock D' B) (w : A ≃ₜ* B) (g z : D.Z) :
    S.lift T (adjust w (S.f g).2) z = S.lift T w (g*z*g⁻¹) := by
  apply T.f.injective
  rw [S.lifted,S.lifted,map_mul S.f,map_mul S.f,map_inv S.f]
  simp only [Prod.fst_mul,Prod.fst_inv,Prod.snd_mul,Prod.snd_inv,
    adjust_apply,mul_comm (S.f g).1 (S.f z).1,mul_inv_cancel_right]

end WeilDescent
end ReturnComparison.Gaussian
