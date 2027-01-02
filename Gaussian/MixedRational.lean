import Gaussian.MixedGlobal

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


open GeneralLinearForms.Unique (SameFrobeniusEigenvalues)
open Twisted

theorem twin_table {D D' : LocalLanglandsTheory.Datum} (S : Parameters.Clock D A)
    (T : Parameters.Clock D' B) (h : CompleteTests D) (l : CompleteTests D')
    (j : Probe (A := A) (B := B) S.frobenius T.frobenius) :
    table S j.left = table T j.right := by
  rw [table,table,Germ.coe_eq,EventuallyEq,tests_rational]
  filter_upwards [test_at S h j.left_char,test_at T l j.right_char,j.twin] with p a b k u e
  obtain ⟨x,c⟩ := frobenius_nonempty S p
  obtain ⟨y,d⟩ := frobenius_nonempty T p
  exact (a u e _ c).trans ((k x y c d u.m).trans (b u e _ d).symm)

theorem from_rational (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (j : Probe (A := factor s) (B := factor t) (splitClock s).frobenius (splitClock t).frobenius) :
    ∃ P : Isobaric ℚ,
      (∀ z, j.left (s.f z).2 = L.χ baseQ P z) ∧
      (∀ z, j.right (t.f z).2 = M.χ baseQ P z) := by
  let F := pullChar (basePart (splitClock s)) ⟨j.left,positive_iff.mp j.left_char⟩
  let G := pullChar (basePart (splitClock t)) ⟨j.right,positive_iff.mp j.right_char⟩
  have c : recording (original L).datum baseQ F = recording (original M).datum baseQ G :=
    twin_table (splitClock s) (splitClock t) (native_complete a r) (native_complete a q) j
  obtain ⟨P,u⟩ := records_native r (f := F)
  obtain ⟨g,v⟩ := native_records q baseQ P
  have w : recording (original L).datum baseQ F = recording (original M).datum baseQ g :=
    recordings_eq.mpr ((native_uniform (unramified a) r q u v).mono fun _ b z e =>
      b z e _ _ (z.prime_choice _) (z.prime_choice _))
  have k : G = g := native_injective a q (c.symm.trans w)
  rw [← k] at v
  exact ⟨P,fun z => u (atBase _ z),fun z => v (atBase _ z)⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
