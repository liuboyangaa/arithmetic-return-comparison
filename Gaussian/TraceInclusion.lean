import Gaussian.MixedCriterion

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


def TraceInclusion (L M : Langlands) : Prop :=
  Inclusion (L.χ baseQ) (M.χ baseQ)

theorem from_inclusion (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (k : TraceInclusion L M) : MixedFrobenius s t := by
  let S := splitClock s
  let T := splitClock t
  choose U l b using from_rational s t a r q
  have c : Inclusion (Probe.left (A := factor s) (B := factor t)
      (F := S.frobenius) (G := T.frobenius)) Probe.right := by
    refine Inclusion.pull k (sec S).toMonoidHom (compactPart T).toMonoidHom U ?_ b
    intro j x
    have z := l j (s.f.symm (1,x))
    rw [s.f.apply_symm_apply] at z
    exact z
  have d : Rich T.frobenius :=
    fun O o i => frequently_cofinite_iff_infinite.mp (shape_dense t O o i)
  have : Nonempty Nat.Primes := ⟨⟨2,Nat.prime_two⟩⟩
  exact c.dense_target (fun j => continuous_char j.right_char) d

theorem trace_iff (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (u : Shape.Shape L) (v : Shape.Shape M)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ) :
    TraceInclusion L M ↔ ∃ e, Compatible s t φ ψ e := by
  refine ⟨fun k => mixed_global s t a r q u v h m n (from_inclusion s t a r q k),?_⟩
  rintro ⟨e,k⟩
  exact inclusion_of_hom (w := e.toMonoidHom) fun P z => (k.rational P z).symm

end WeilDescent.Native
end ReturnComparison.Gaussian
