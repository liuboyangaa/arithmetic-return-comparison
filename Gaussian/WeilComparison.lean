import Gaussian.WeilExact

/-! One topological comparison preserving the time splitting, all
field labels and the two fixed projections to W. -/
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

theorem exact_simultaneous (h : W.IsWeil) (l : Linked F θ) (k : Linked G ψ)
    (q : Surjective θ)
    (a : ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb),
      Correspondence F.datum j ∧ Correspondence G.datum j)
    (r : Isogenous S.frobenius T.frobenius S.γ T.γ)
    (d : CentralKernel.Separated (Der B)) :
    ∃ e : A ≃ₜ* B, CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ e ∧
      (∀ z : Z, ψ (S.lift T e z) = θ z) ∧
      (∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qb)
        (n : ℕ) (ρ : Y → LocalLanglandsTheory.Mat n) (P : RamanujanSelberg.RealIsobaricSum E),
        G.datum.Attached j ρ P ↔ F.datum.Attached j (ρ ∘ S.lift T e) P) := by
  obtain ⟨w,s,_⟩ := CentralKernel.lift r d
  have b := a _ baseQ
  obtain ⟨e,t,u⟩ := fix_quotient S T h l k q b.1 b.2 s
    (Filter.Eventually.of_forall (fun n => a _ (towerAt n))).frequently
  have c := S.of_keeps T b.1 b.2 t
  exact ⟨e,t,u,fun E _ _ j _ _ _ => c.same_attached (a E j).1 (a E j).2⟩

end WeilDescent
end ReturnComparison.Gaussian
