import Gaussian.NativeLocal

/-! The native character on L.sub, transferred without choices to
the subgroup used by the return tests. -/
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

def Records (L : Langlands) (i : K →+* Qb) (P : Isobaric K)
    (f : positive (fieldGroup (original L).datum i)) : Prop :=
  ∀ z, f.val z = L.χ i P z.val

theorem native_records (r : FiniteLaws L K) (i : K →+* Qb) (P : Isobaric K) :
    ∃ f, Records L i P f := by
  obtain ⟨ρ,u⟩ := (r.bijection i).parameter P
  unfold Records
  change ∃ f : positive (↥(show Subgroup L.Z from fieldGroup (original L).datum i)), ∀ z, f.val z = L.χ i P z.val
  rw [← same_group]
  exact ⟨of_rep ρ,fun z => (u z).symm⟩

theorem records_native (r : FiniteLaws L K) {f : positive (fieldGroup (original L).datum i)} :
    ∃ P, Records L i P f := by
  unfold Records
  revert f
  change ∀ f : positive (↥(show Subgroup L.Z from fieldGroup (original L).datum i)), ∃ P, ∀ z, f.val z = L.χ i P z.val
  rw [← same_group]
  intro f
  obtain ⟨n,ρ,rfl⟩ := Spectrum.exists_rep f
  obtain ⟨P,u,_⟩ := (r.bijection i).automorphic n ρ
  exact ⟨P,fun z => (u z).symm⟩

theorem char_inv {G : Type} [Group G] [TopologicalSpace G] (f : positive G) (g : G) :
    f.val g⁻¹ = conj (f.val g) := by
  obtain ⟨n,ρ,rfl⟩ := Spectrum.exists_rep f
  change (ρ g⁻¹).val.trace = conj (ρ g).val.trace
  rw [map_inv]
  exact Matrix.trace_conjTranspose _

theorem native_value (r : FiniteLaws L K) {f : positive (fieldGroup (original L).datum i)}
    (u : Records L i P f) {s : Test i} (a : (original L).datum.prime s.p x = s.P)
    {b : Multiset ℂ} (t : Satake P s.v b) :
    f.val (s.lift x a) = conj (powerSum s.m b) := by
  have z : f.val (s.lift x a)⁻¹ = powerSum s.m b :=
    (u _).trans (native_at_inverse r (s.at_lift a) s.c t)
  rw [char_inv] at z
  rw [← z]
  exact (star_star _).symm

end WeilDescent.Native
end ReturnComparison.Gaussian
