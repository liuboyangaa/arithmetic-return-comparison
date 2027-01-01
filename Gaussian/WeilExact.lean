import Gaussian.WeilAdjust

/-! Exact equality for the fixed projections over the same Weil group.
Only the source projection has to be surjective. -/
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
variable [CompactSpace A] [CompactSpace B] [T2Space B]
    (S : Parameters.Clock F.datum A) (T : Parameters.Clock G.datum B)
    {w : A ≃ₜ* B}

omit [IsTopologicalGroup B] [CompactSpace B] [T2Space B] in
theorem fix_quotient (h : W.IsWeil) (l : Linked F θ) (k : Linked G ψ) (q : Surjective θ)
    (b : Correspondence F.datum baseQ) (b' : Correspondence G.datum baseQ)
    (s : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (a : ∃ᶠ n in atTop, Correspondence F.datum (towerAt n) ∧
      Correspondence G.datum (towerAt n)) :
    ∃ e : A ≃ₜ* B, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ e ∧
      ∀ z : Z, ψ (S.lift T e z) = θ z := by
  obtain ⟨u,p,t⟩ := inner_of_linked h l k (e := S.lift T w) (S.of_keeps T b b' s) a
  obtain ⟨g,r⟩ := q u⁻¹
  have m : S.γ (S.f g).2 = 1 := by
    refine (S.gal g).trans ?_
    change F.π g = 1
    rw [← l.gal,r,map_inv,p,inv_one]
  refine ⟨_,preserves_adjust s m,fun z => ?_⟩
  refine (congrArg ψ (lift_adjust S T w g z)).trans ?_
  have d : ψ (S.lift T w (g*z*g⁻¹)) = u * θ (g*z*g⁻¹) * u⁻¹ := t _
  refine d.trans ?_
  rw [map_mul θ,map_mul θ,map_inv θ,r]
  group

end WeilDescent
end ReturnComparison.Gaussian
