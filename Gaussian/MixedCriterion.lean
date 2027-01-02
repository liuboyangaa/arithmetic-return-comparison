import Gaussian.MixedRational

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


def RationalHom (L M : Langlands) : Prop :=
  ∃ w : L.Z →* M.Z, ∀ (P : Isobaric ℚ) z, M.χ baseQ P (w z) = L.χ baseQ P z

theorem mixed_needed (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (k : RationalHom L M) : MixedFrobenius s t := by
  obtain ⟨e,d⟩ := k
  let S := splitClock s
  let T := splitClock t
  let w := (compactPart T).toMonoidHom.comp (e.comp (sec S).toMonoidHom)
  have b : Rich T.frobenius :=
    fun O o i => frequently_cofinite_iff_infinite.mp (shape_dense t O o i)
  have : Nonempty Nat.Primes := ⟨⟨2,Nat.prime_two⟩⟩
  unfold MixedFrobenius Spectra
  refine MixedMoments.necessary (w := w) (fun j => continuous_char j.right_char) b ?_
  intro j x
  obtain ⟨P,l,m⟩ := from_rational s t a r q j
  have v := l (s.f.symm (1,x))
  rw [s.f.apply_symm_apply] at v
  exact v.trans ((d P _).symm.trans (m _).symm)

theorem mixed_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    MixedFrobenius s t ↔ ∃ e, Compatible s t φ ψ e := by
  refine ⟨mixed_global s t a r q u v h m n,?_⟩
  rintro ⟨e,k⟩
  exact mixed_needed s t a r q ⟨e.toMonoidHom,k.rational⟩

theorem abstract_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    RationalHom L M ↔ ∃ e, Compatible s t φ ψ e := by
  refine ⟨fun k => mixed_global s t a r q u v h m n (mixed_needed s t a r q k),?_⟩
  rintro ⟨e,k⟩
  exact ⟨e.toMonoidHom,k.rational⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
