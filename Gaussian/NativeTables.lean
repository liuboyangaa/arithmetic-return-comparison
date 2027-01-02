import Gaussian.NativeDeterminant
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]


theorem complete_tables (l : CompleteTests D')
    {e : Matching D D' baseQ} (p : Parameters.Preserves e)
    (u : FiniteCharacters A) : tables S ⊆ tables T := by
  rintro _ ⟨f,t,rfl⟩
  have z := ((s_char A).1 f).mp t
  clear t
  induction z using AddSubmonoid.closure_induction with
  | mem x a =>
    obtain ⟨n,ρ,r,rfl⟩ := a
    exact complete_atom S T l p u ρ r
  | zero => exact table_zero S T
  | add _ _ _ _ a b => exact table_add S T a b


open GeneralLinearForms.MainStatements₂ (Langlands Foundations)

theorem native_tables {L M : Langlands} (R : Parameters.Clock (original L).datum A)
    (P : Parameters.Clock (original M).datum B) (a : Foundations ℚ)
    (r : FiniteLaws L ℚ) (t : FiniteLaws M ℚ) (u : FiniteCharacters A)
    (v : FiniteCharacters B) : tables R = tables P := by
  obtain ⟨_,p,_⟩ := native_matching a r t
  obtain ⟨_,q,_⟩ := native_matching a t r
  exact Set.Subset.antisymm (complete_tables R P (native_complete a t) p u)
    (complete_tables P R (native_complete a r) q v)

end WeilDescent.Native
end ReturnComparison.Gaussian
