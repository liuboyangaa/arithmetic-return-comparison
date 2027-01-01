import Gaussian.FixedTransfer
import Gaussian.OpenGroupInputs
import Gaussian.OpenIntersection

/-! A rank-one character annihilating powers on one generator
coset is a coboundary on the full idèle class group. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open NumberField Filter Topology Function GaussianFoundations.Ideles
open SteinbergRankThree (adeleMap₃ adeleMap_comp₂ continuous_adeleMap₄ adeleMap_algebraMap₆)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self
  exists_classMap arch_adeleMap₃ ev_adeleMap_eq_one_iff)
open GeneralLinearForms.MainStatements₂.Weil2
open GaussianFoundations.Motives (Qbar GalQ)
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field K] [NumberField K] {W : Candidate}

variable {i : F →+* Qbar} {u v w : W.W}
open scoped Classical

variable [Algebra E F] [IsGalois E F] {τ : Gal(F/E)}

omit [IsGalois E F] [NumberField E] in
theorem fixed_pos (τ : Gal(F/E)) (x : Class F) : pos (go τ x) = pos x := by
  have k : pos (boundary τ x) = 0 := by
    by_contra e
    have t := abs_pos.mpr e
    obtain ⟨M,b⟩ := ((boundary_compact τ).image continuous_pos.abs).bddAbove
    obtain ⟨n,r⟩ := exists_nat_gt (M / |pos (boundary τ x)|)
    have l : |pos (boundary τ (x^n))| ≤ M := b ⟨_,⟨x^n,rfl⟩,rfl⟩
    rw [map_pow,pos_pow,abs_mul,Nat.abs_cast] at l
    exact (not_lt.mpr l) ((div_lt_iff₀ t).mp r)
  rw [boundary_apply,pos_div,sub_eq_zero] at k
  exact k.symm

open GeneralLinearForms.Unique
theorem coset_coboundary (h : W.IsWeil) (g : ∀ σ, σ ∈ Submonoid.powers τ)
    (a : W.act w i = i.comp τ.toRingEquiv.toRingHom)
    (χ : Class F →ₜ* Circle) (e : ∀ v ∈ W.sub i,
      χ (W.artin i ((w*v)^orderOf τ)) = 1) :
    ∃ ψ : Class F →ₜ* Circle, ∀ x, χ x = ψ (go τ⁻¹ x) / ψ x := by
  have one : χ (W.artin i (w^orderOf τ)) = 1 := by simpa using e 1 (one_mem _)
  have k (x : Class F) (m : go τ⁻¹ x = x) : χ x = 1 := by
    have y : go τ x = x := by
      calc go τ x = go τ (go τ⁻¹ x) := congrArg _ m.symm
           _ = _ := by rw [← go_mul,mul_inv_cancel,go_one]
    obtain ⟨v,t,n,r⟩ := fixed_as_powers h g a y
    have p := congrArg χ r
    rw [map_mul,map_mul,map_pow,one,e _ t,one_pow,mul_one,mul_one] at p
    exact p
  obtain ⟨ψ,l⟩ := IdeleClassHilbertNinety.factor_class s_char (s_dual s_char)
    (go τ⁻¹) (fixed_pos _) (real_fixed _) χ k
  exact ⟨ψ,fun x => congrArg (fun f : Class F →ₜ* Circle => f x) l⟩

end WeilDescent

end ReturnComparison.Gaussian
