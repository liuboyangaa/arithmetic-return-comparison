import Gaussian.Avoidance

/-! Membership in a fixed number field detected by absolute residue tests.
Residues may choose a different representative for each prime upstairs. -/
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

def Resides (i : K →+* Qb) (y : 𝓞 Qb) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ P : Ideal (𝓞 Qb), P.IsMaximal →
    (p.val : 𝓞 Qb) ∈ P → ∃ x : 𝓞 K, y - RingOfIntegers.mapRingHom i x ∈ P

theorem residue_fixed {y : 𝓞 Qb} (a : DenseLifts) (b : Resides i y)
    (h : σ ∈ fixing i) : σ • y = y := by
  by_contra g
  let U := (fixing i : Set GQ) ∩ {τ | τ y.val = σ y.val}
  have o : IsOpen U := (fixing_open i).inter (Motives.GalQ.isOpen_apply _ _)
  obtain ⟨q,⟨τ,⟨u,t⟩,Q,mx,l,d⟩,m,r⟩ :=
    ((a U o ⟨σ,h,rfl⟩).and_eventually (b.and (avoid (sub_ne_zero.mpr g)))).exists
  obtain ⟨x,k⟩ := m Q mx l
  let z := RingOfIntegers.mapRingHom i x
  have e : τ • z = z := RingOfIntegers.ext
    ((IntermediateField.mem_fixingSubgroup_iff (absolute i).fieldRange τ).mp u _ ⟨x,rfl⟩)
  have f : τ • y = σ • y := RingOfIntegers.ext t
  have v := clear_degree (m := 1) (p := q) mx l (pow_one q.val).symm
    (by simpa using d : Deg Q q.val τ (-(1 : ℤ))) (y-z)
  have w := mx.isPrime.mem_of_pow_mem _ ((Q.sub_mem_iff_left k).mp v)
  rw [smul_sub,e,f] at w
  exact r Q mx l (by simpa only [z,sub_sub_sub_cancel_right] using Q.sub_mem w k)

theorem residue_field {y : 𝓞 Qb} (a : DenseLifts) :
    Resides i y ↔ ∃ x : 𝓞 K, RingOfIntegers.mapRingHom i x = y := by
  constructor
  · intro b
    have m : y.val ∈ (absolute i).fieldRange :=
      (InfiniteGalois.fixedField_fixingSubgroup (absolute i).fieldRange).le
        fun σ => congrArg Subtype.val (residue_fixed a b σ.2)
    obtain ⟨x,hx⟩ := m
    have h : IsIntegral ℤ x := by
      refine (isIntegral_algHom_iff ((absolute i).restrictScalars ℤ) (absolute i).injective).mp ?_
      change IsIntegral ℤ ((absolute i).toRingHom x)
      rw [hx]
      exact y.2
    exact ⟨⟨x,h⟩,RingOfIntegers.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact Eventually.of_forall fun _ _ _ _ => ⟨x,by simp⟩

end WeilDescent.Arithmetic
end ReturnComparison.Gaussian
