import Gaussian.NativeSingle

/-! Recover ordinary absolute Galois density from the compact
negative-degree tests. This step uses no idele class characters. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Arithmetic
open GaussianFoundations GaussianFoundations.Ideles
open GeneralLinearForms.Unique (Cpt)
open GeneralLinearForms.MainStatements₂
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization
open scoped Classical Pointwise
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    {i : K →+* Qb} {p : Nat.Primes} {n : ℕ} {P : Ideal (𝓞 Qb)} {σ : GQ}
    {D : LocalLanglandsTheory.Datum} {A : Cpt} {L : Langlands}

def DenseLifts : Prop :=
  ∀ U : Set GQ, IsOpen U → U.Nonempty →
    ∃ᶠ p : Nat.Primes in cofinite, ∃ σ ∈ U, ∃ P : Ideal (𝓞 Qb),
      P.IsMaximal ∧ (p.val : 𝓞 Qb) ∈ P ∧ Deg P p σ (-1)

theorem dense_lifts {S : Parameters.Clock D A} (r : DensePlaces S) : DenseLifts := by
  intro U o e
  obtain ⟨z,h⟩ := e
  obtain ⟨x,m⟩ := S.onto z
  have b : (S.γ ⁻¹' U).Nonempty := ⟨x,by simpa [m] using h⟩
  refine (r _ (o.preimage S.γ.continuous) b).mono ?_
  rintro p ⟨a,l,g,c,d,u⟩
  obtain ⟨y,rfl⟩ := isConj_iff.mp u
  refine ⟨S.γ _,l,_,(prime_over D p (sec S y)⁻¹).1,(prime_over D p (sec S y)⁻¹).2,?_⟩
  rw [map_mul,map_mul,map_inv,S.gal,map_mul,D.s_gal,mul_one,D.w_gal _ _ _ d]
  obtain ⟨a,b,k,t⟩ := d
  refine ⟨a,b,k,fun v => ?_⟩
  have j : D.gal (sec S y) = S.γ y := by rw [← S.gal,sec_val]
  rw [LocalLanglandsTheory.Datum.prime,Ideal.mem_comap,map_inv,j]
  change (S.γ y)⁻¹ • _ ∈ D.P p
  simpa only [mul_smul,smul_sub,smul_pow',inv_smul_smul] using t ((S.γ y)⁻¹ • v)

theorem original_dense (a : Shape.Shape L) : DenseLifts := by
  obtain ⟨s⟩ := a.split
  exact dense_lifts (Native.shape_dense s)

end WeilDescent.Arithmetic
end ReturnComparison.Gaussian
