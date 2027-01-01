import Gaussian.RefineAction
import Gaussian.InfinityGrade

/-! Eliminating the compact-group Types condition. St_weil is the
specific number-field infinity-type statement from the upstream
isogeny development. It has no input from either compact group. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal HCh mv Types St_weil)
open GaussianFoundations GaussianFoundations.Ideles
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W} {V : Subgroup A}

open GeneralLinearForms.Unique (act CircleCharacters)

theorem weil_types (a : St_weil) (h : W.IsWeil) (u : GeneralLinearForms.Unique.Over S.γ)
    (t : ∀ z, W.gal (φ z) = D.gal z) (q : Surjective φ) (p : IsProperMap φ)
    (k : KilledBelow D φ) : Types A := by
  intro H o
  obtain ⟨E,_,_,_,_,i,V,N,d,l,b,s,c,j,w⟩ := refine_action S u t H o
  obtain ⟨T,R,r⟩ := pairing S h t q p k b j
  obtain ⟨δ,m,f,e,g,η,x,y⟩ := a E
  obtain ⟨v,rfl⟩ := s δ
  have z (v : A) (χ : V →ₜ* Circle) :
      grade T m (act v χ.toMonoidHom) = m (mv (d v) (T χ)) :=
    grade_action S h q j r v (d v) (w v) m χ
  have div := pair_divisible S h t q p k j r η
  refine ⟨V,N,v,grade T m,l,b,(c _).mp (by rw [map_pow,f]),?_,?_,(R η).toMonoidHom,
    (R η).continuous,?_,?_⟩
  · intro α β B C
    constructor
    · refine (grade_val (T := T) m (⟨α,B⟩ * ⟨β,C⟩)).trans ?_
      rw [map_mul,(e _ _).1,← grade_val (T := T) m ⟨α,B⟩,← grade_val (T := T) m ⟨β,C⟩]
    · exact (z v ⟨α,B⟩).trans (((e _ 1).2).trans (congrArg Neg.neg (grade_val m ⟨α,B⟩).symm))
  · intro α n B P Z
    let χ : V →ₜ* Circle := ⟨α,B⟩
    have zero (σ : Gal(E/ℚ)) : m (mv σ (T χ)) = 0 := by
      obtain ⟨v,rfl⟩ := s σ
      exact (z v χ).symm.trans (Z v)
    obtain ⟨ψ,F⟩ := g (T χ) n P zero
    let a : (V →ₜ* Circle) →* CircleCharacters V := .mk' (·.toMonoidHom) fun _ _ => rfl
    have J := a.isOfFinOrder (R.isOfFinOrder F)
    rw [map_div,pair_retract S r,map_div,map_pow,map_pow] at J
    exact ⟨_,(R ψ).continuous,J⟩
  · rw [grade_val,grading_constant m (fun x y => (e x y).1) div,x]
  · intro g gV
    refine (z g (R η)).trans ?_
    have E := grading_constant (fun χ => m (mv (d g) χ))
      (fun x y => (e (mv (d g) x) (mv (d g) y)).1) div
    refine E.trans (y _ ?_)
    rintro ⟨n,t⟩
    change d v ^ n = d g at t
    have b := (c ((v^n)⁻¹*g)).mp (by rw [map_mul,map_inv,map_zpow,t,inv_mul_cancel])
    apply gV
    simpa using Subgroup.mul_mem_sup (zpow_mem_zpowers v n) b

open GeneralLinearForms.MainStatements₂ (Langlands)

theorem original_types (L : Langlands) {u : L.Z →ₜ* W.W}
    (P : Parameters.Clock (original L).datum A)
    (a : St_weil) (h : W.IsWeil) (o : GeneralLinearForms.Unique.Over P.γ)
    (p : W.IsQuotient L u) : Types A :=
  weil_types P a h o (original_link L p).gal p.onto p.proper (original_below L p)

end WeilDescent
end ReturnComparison.Gaussian
