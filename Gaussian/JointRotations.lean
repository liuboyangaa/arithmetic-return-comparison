import Gaussian.JointPlaces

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


def rotate (t : Shape.Splitting M)
    (c : Option Nat.Primes → factor t) (i : Option Nat.Primes) : M.Z :=
  sec (splitClock t) (c i)

theorem drop_time (z y : M.Z) :
    t.f.symm (1,(t.f z).2) * y * (t.f.symm (1,(t.f z).2))⁻¹ = z*y*z⁻¹ := by
  apply t.f.injective
  rw [map_mul,map_mul,map_inv,t.f.apply_symm_apply,map_mul,map_mul,map_inv]
  apply Prod.ext
  · simp only [Prod.fst_mul,Prod.fst_inv,one_mul,inv_one,mul_one]
    rw [mul_comm (t.f z).1, mul_inv_cancel_right]
  · rfl

theorem all_places (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    PlaceTest φ ψ (rotate t) ↔ ∃ e, Compatible s t φ ψ e ∧ ∃ z, LocalAt e z := by
  have b : Continuous (rotate t) := continuous_pi fun _ =>
    (sec (splitClock t)).continuous.comp (continuous_apply _)
  rw [places_iff s t (rotate t) a r q u v h m n b]
  constructor
  · rintro ⟨e,g,z,w⟩
    exact ⟨e,g,rotate t z,w⟩
  · rintro ⟨e,g,z,w⟩
    refine ⟨e,g,fun i => (t.f (z i)).2,sample_places.mpr fun i => ?_⟩
    exact (sample_places.mp w i).trans (drop_time t _ _).symm

end WeilDescent.Native
end ReturnComparison.Gaussian
