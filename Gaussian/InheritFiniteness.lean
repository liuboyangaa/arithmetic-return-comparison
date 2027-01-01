import Gaussian.CompactExponent

/-! One arithmetic input forces the compact character finiteness
property on all clocked rational correspondents. -/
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

include S T in
theorem inherit_finiteness (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (u : FiniteCharacters B) : FiniteCharacters A := by
  obtain ⟨e,p,_⟩ := unique_comparison h l
  intro η
  obtain ⟨ξ,k⟩ := transfer_line p (η.comp (basePart S))
  obtain ⟨n,t,q⟩ := compact_exponent T u ξ
  have w : circlePositive (η.comp (basePart S)) ^ n =
      circlePositive ((ξ.comp (baseTick T)).comp (baseTime S)) ^ n := by
    apply e.injective
    rw [map_pow,map_pow,k,q,transfer_time S T l p]
  refine ⟨n,t,fun x => Circle.ext ?_⟩
  have g := congrFun (congrArg Subtype.val w) (baseSection S x)
  change (η (basePart S (baseSection S x)) : ℂ)^n =
    (ξ (baseTick T (baseTime S (baseSection S x))) : ℂ)^n at g
  have v : baseTime S (baseSection S x) = 1 := congrArg Prod.fst (sec_val S x)
  rw [base_retract,v,map_one,map_one,Circle.coe_one,one_pow] at g
  rw [Circle.coe_pow,g,Circle.coe_one]

open GeneralLinearForms.MainStatements₂ (Langlands)
open Realization
theorem universal_tables (L : Langlands) (P : Parameters.Clock (original L).datum B)
    {ψ : L.Z →ₜ* W.W} (h : W.IsWeil) (p : W.IsQuotient L ψ)
    (a : Correspondence D baseQ) (b : Correspondence (original L).datum baseQ) :
    tables S = tables P := by
  have z := quotient_characters L P h p
  exact automatic_tables S P a b (inherit_finiteness S P a b z) z

end WeilDescent
end ReturnComparison.Gaussian
