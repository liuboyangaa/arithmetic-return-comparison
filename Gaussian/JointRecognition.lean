import Gaussian.JointLift

noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}

open MixedMoments
open GeneralLinearForms.Unique (IsUnitaryRepCharacter Alike)

open JointDiagrams
variable {F : L.Z → M.Z}


theorem detects_map (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    AllAt φ ψ (L.χ baseQ) (M.χ baseQ) F ↔ ∃ e, Compatible s t φ ψ e ∧ F = ⇑e := by
  constructor
  · intro z
    obtain ⟨w,p,f⟩ := exact_lift s t a r q u v h m n z
    let S := splitClock s
    let T := splitClock t
    have C : TestComparison (original L).datum (original M).datum (S.lift T w) :=
      ⟨S.over_gal T p.1,S.open_map,native_complete a r,
        test_rational S T (native_complete a r) (native_complete a q) p.2⟩
    refine ⟨S.lift T w,⟨fun x => ?_,C.lies,fun x => ?_,native_labels C (unramified a) r q baseQ,
      fun _ _ _ l j k => native_labels C l j k⟩,(funext f).symm⟩
    · exact (congrArg ψ (f x)).trans (z.1 x)
    · exact congrArg Prod.fst (S.lifted T w x)
  · rintro ⟨e,c,rfl⟩
    refine ⟨c.overW,fun j x y z => ?_⟩
    rw [← c.rational,map_mul,map_mul,map_inv]

theorem label_continuous (q : FiniteLaws M ℚ) (P : Isobaric ℚ) : Continuous (M.χ baseQ P) := by
  obtain ⟨g,d⟩ := native_records q baseQ P
  obtain ⟨n,ρ,rfl⟩ := exists_rep g
  have c : Continuous (of_rep ρ).val := ρ.continuous.subtype_val.matrix_trace
  exact (c.comp (atBase _).continuous).congr fun x => d (atBase _ x)

include t in
theorem compact_fibres (n : W.IsQuotient M ψ) (z : W.W) :
    IsCompact {b | ψ b = z} := by
  obtain ⟨b,rfl⟩ := n.onto z
  have k : IsCompact {a : M.Z | ψ a = 1} := kernel_compact (splitClock t) (original_below M n)
  convert k.image (continuous_id.mul (continuous_const (y := b))) using 1
  ext x
  constructor
  · intro d
    exact ⟨x*b⁻¹,show ψ (x*b⁻¹) = 1 by rw [map_mul,map_inv,mul_inv_eq_one.mpr d],
      inv_mul_cancel_right x b⟩
  · rintro ⟨x,d,rfl⟩
    change ψ (x*b) = ψ b
    rw [map_mul,show ψ x = 1 from d,one_mul]

end WeilDescent.Native
end ReturnComparison.Gaussian
