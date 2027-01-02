import Gaussian.ProjectCharacters

/-! Rational test representatives on the two sides can be picked by
unrelated instances of choice. Compare their characters using unramifiedness. -/

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory Parameters Spectrum
open GaussianFoundations.Motives (GalQ)
open WeilDescent WeilDescent.Native
open scoped Classical
variable {D D' : LocalLanglandsTheory.Datum} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
open Twisted
namespace Map
variable (f : Map D B) {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  {e : f.datum.Z ≃ₜ* D'.Z}

theorem project_reads (h : CompleteTests D) (F : f.datum.Z → ℂ)
    (w : IsUnitaryRepCharacter F) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      F (f.π (s.value D).val) = F (s.value f.datum).val := by
  let χ : positive (fieldGroup f.datum baseQ) := ⟨_,restriction_positive w baseQ⟩
  obtain ⟨_,ρ,k,j⟩ := matrix_form χ
  obtain ⟨a,r⟩ := h.2 _ _ (f.pull k)
  have z := recordings_eq.mp ((reads_unr (f.pull k) r).trans
    (reads_unr k (f.spherical.mpr r)).symm)
  filter_upwards [z] with p b s d
  have c : χ.val (f.field baseQ (s.value D)) = χ.val (s.value f.datum) := by
    rw [← j]
    exact b s d
  exact c

theorem across (h : CompleteTests D) (p : IsOpenMap f.π) (r : RationalRead e)
    {F G : D.Z → ℂ} (a : IsUnitaryRepCharacter F) (b : IsUnitaryRepCharacter G)
    (k : ∀ x, f.π x = 1 → G x = G 1)
    (c : ∀ᶠ q : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = q →
      ∀ y, e (f.π y) = (s.value D').val → F (s.value D).val = G y) : F = G := by
  let χ : positive D.Z := ⟨_,positive_iff.mp b⟩
  obtain ⟨τ,t⟩ := (char_iff _ p f.surj χ).mp k
  have j := positive_iff.mpr τ.property
  apply test_separation h a b
  filter_upwards [c,f.project_reads h _ j,r _ j] with q m d l s w
  obtain ⟨y,z⟩ := f.surj (e.symm (s.value D').val)
  have p : ∀ x, τ.val (f.π x) = G x := t
  rw [m s w y (by rw [z,e.apply_symm_apply]),← p,← p,z,d s w,l s w]

end Map
end Reduction
end ReturnComparison.Gaussian
