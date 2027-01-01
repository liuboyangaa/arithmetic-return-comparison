import Gaussian.SectionCharacters

/-! The cyclic character condition for each open subgroup can be
proved using only the projection to the fixed Weil candidate. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal componentMapKernel)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ Qbar)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Topology Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W}

open GeneralLinearForms.Unique (Normalises)
variable {V : Subgroup A} {g : A} {r : ℕ}

theorem coset_pow (n : Normalises g V) (m : g^r ∈ V) (v : A) (l : v ∈ V) :
    (g*v)^r ∈ V := by
  have e (k : ℕ) : (g*v)^k * (g^k)⁻¹ ∈ V := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := (n _).mpr (mul_mem l ih)
      rw [pow_succ' (g*v) k, pow_succ' g k, show g*v*(g*v)^k*(g*g^k)⁻¹ =
        g*(v*((g*v)^k*(g^k)⁻¹))*g⁻¹ by group]
      exact a
  exact (V.mul_mem_cancel_right (inv_mem m)).mp (e r)

theorem hilbert_step (h : W.IsWeil)
    (t : ∀ z, W.gal (φ z) = D.gal z) (q : Surjective φ) (p : IsProperMap φ)
    (k : KilledBelow D φ) (o : IsOpen (V : Set A))
    (j : ∀ z, φ z ∈ W.sub i ↔ (S.f z).2 ∈ V)
    (n : Normalises g V) (b : g ∉ V) (u : r.Prime) (m : g^r ∈ V)
    (σ : Gal(K/ℚ)) (a : W.act (φ (sec S g)) i = i.comp σ.toRingEquiv.toRingHom)
    (η : V →ₜ* Circle) (d : ∀ v x : V, x.1 = (g * v) ^ r → η x = 1) :
    ∃ ξ : V →ₜ* Circle, ∀ v x : V, x.1 = g⁻¹ * v * g → η v = ξ x / ξ v := by
  obtain ⟨χ,l⟩ := rank_one_descent S h t q p k o j η
  obtain ⟨ψ,y⟩ := prime_coset h u a (mt (in_section S j g).mp b)
    (by rw [← map_pow,← map_pow];exact (in_section S j _).mpr m)
    χ (powers_killed S q j η d (coset_pow n m) χ l)
  obtain ⟨ξ,z⟩ := section_char S h j ψ
  refine ⟨ξ,fun v x e => ?_⟩
  rw [← l (sec S v) v (by rw [sec_val]),y _ ((in_section S j _).mpr v.2),z,z,e,
    map_mul (sec S),map_mul (sec S),map_inv (sec S),map_mul φ,map_mul φ,map_inv φ]

end WeilDescent

end ReturnComparison.Gaussian
