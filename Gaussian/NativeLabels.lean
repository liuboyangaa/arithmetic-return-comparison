import Gaussian.NativeCorrection

/-! All original labels at every field are carried by the same test comparison.
The equality covers every element including those above ramified places. -/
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

variable {e : L.Z ≃ₜ* M.Z}

theorem native_labels (C : TestComparison (original L).datum (original M).datum e)
    (a : Unramified K) (r : FiniteLaws L K) (t : FiniteLaws M K)
    (i : K →+* Qb) (P : Isobaric K) (z : L.Z) : M.χ i P (e z) = L.χ i P z := by
  obtain ⟨f,u⟩ := native_records r i P
  obtain ⟨g,w⟩ := native_records t i P
  have q : e z ∈ M.sub i ↔ z ∈ L.sub i := by
    rw [mem_native,mem_native]
    exact lies_iff C.lies i z
  by_cases k : z ∈ L.sub i
  · let b : fieldGroup (original L).datum i := ⟨_,mem_native.mp k⟩
    have h := test_detect C.lies C.opens C.base C.reads (native_uniform a r t u w) b
    rw [u,w] at h
    exact h.symm
  rw [(t.bijection i).off P _ (mt q.mp k),(r.bijection i).off P _ k]

end WeilDescent.Native
end ReturnComparison.Gaussian
