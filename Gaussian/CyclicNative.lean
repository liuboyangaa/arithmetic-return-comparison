import Gaussian.CyclicDetection

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open WeilDescent WeilDescent.Native
open GeneralLinearForms.Unique (CentralIsogenyKernel Adapted)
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


open GeneralLinearForms.Unique (componentMapKernel pre Alike)
open GaussianFoundations.Motives (GalQ)
open OpenGroups CyclicLift
open GeneralLinearForms.Unique (Rel Strong)

theorem records_extension (k : FiniteLaws L K)
    {f : positive (fieldGroup (original L).datum i)} (j : Records L i P f)
    (x : L.Z) : extendZero f x = L.χ i P x := by
  by_cases b : x ∈ L.sub i
  · let X : fieldGroup (original L).datum i := ⟨x,mem_native.mp b⟩
    exact (zero_on f X).trans (j X)
  · exact (zero_off f x (mt mem_native.mpr b)).trans ((k.bijection i).off P x b).symm

def LabelsAt (L M : Langlands) (x : L.Z) (y : M.Z) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E], Unramified E → FiniteLaws L E → FiniteLaws M E →
    ∀ (i : E →+* Qb) (P : Isobaric E), M.χ i P y = L.χ i P x

theorem all_values (a : Foundations ℚ) (r : FiniteLaws L ℚ) (q : FiniteLaws M ℚ)
    (h : W.IsWeil) (m : W.IsQuotient L φ) (n : W.IsQuotient M ψ)
    {R : Native.factor s → Native.factor t → Prop} (k : Strong (splitClock s).γ (splitClock t).γ R)
    (j : ∀ x y, R x y → Rel (splitClock s).frobenius (splitClock t).frobenius x y)
    (x : L.Z) (y : M.Z) (b : LinkedAt (splitClock s) (splitClock t) R x y) :
    LabelsAt L M x y := by
  have o := native_tables (splitClock s) (splitClock t) a r q
    (quotient_characters L (splitClock s) h m) (quotient_characters M (splitClock t) h n)
  obtain ⟨_,d,_⟩ := native_matching a r q
  intro E _ _ l u v i P
  obtain ⟨f,p⟩ := native_records u i P
  obtain ⟨g,c⟩ := native_records v i P
  have z := label_at (splitClock s) (splitClock t) (native_complete a r) (native_complete a q)
    d o.le k j (native_uniform l u v p c) b
  exact (records_extension v c y).symm.trans (z.symm.trans (records_extension u p x))

end Reduction
end ReturnComparison.Gaussian
