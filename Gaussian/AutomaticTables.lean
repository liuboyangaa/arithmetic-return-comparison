import Gaussian.TorsionTransfer

/-! Equality of compact rational trace tables, independently of
any compact comparison map or Chebotarev hypothesis. -/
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

theorem table_zero : table S 0 ∈ tables T :=
  ⟨0,Twisted.positive_iff.mpr (zero_mem _),rfl⟩

theorem table_add {f g : A → ℂ} (u : table S f ∈ tables T) (v : table S g ∈ tables T) :
    table S (f+g) ∈ tables T := by
  obtain ⟨a,b,h⟩ := u
  obtain ⟨x,y,z⟩ := v
  refine ⟨a+x,Twisted.positive_iff.mpr (add_mem (Twisted.positive_iff.mp b)
    (Twisted.positive_iff.mp y)),?_⟩
  exact congrArg₂ (· + ·) h z

theorem tables_subset (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters A) : tables S ⊆ tables T := by
  obtain ⟨e,p,_⟩ := unique_comparison h l
  rintro _ ⟨f,t,rfl⟩
  have z := ((s_char A).1 f).mp t
  clear t
  induction z using AddSubmonoid.closure_induction with
  | mem x a =>
    obtain ⟨n,ρ,r,rfl⟩ := a
    exact atom_table S T l p u ρ r
  | zero => exact table_zero S T
  | add _ _ _ _ a b => exact table_add S T a b

theorem automatic_tables (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters A) (v : FiniteCharacters B) : tables S = tables T :=
  Set.Subset.antisymm (tables_subset S T h l u) (tables_subset T S l h v)

end WeilDescent
end ReturnComparison.Gaussian
