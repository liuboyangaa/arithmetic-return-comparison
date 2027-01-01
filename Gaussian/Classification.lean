import Gaussian.Components
import Gaussian.Coherence

/-! Essential surjectivity for the original notion of finite overfield.
The predicate FiniteOver permits its witness in a different ambient
universe. No assumption that the target lies inside M.field is used. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory LanglandsGroupTheory MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois
open GaussianFoundations.Motives (HasReadings TrueFrobenius)
open GaussianFoundations.Motives.GaloisCurveConstruction

variable {L : Lin} [World L] [Integers.Large L] [HasReadings L] [Sheaves L] [Places L]
  {Θ : Integers.Theta L} {M : Cover Θ (.prod GalQ)} {A : SubField L}

theorem all_finite (t : TrueFrobenius M) (incl : Θ.field ≤ A) :
    FiniteOver Θ.field A ↔
      ∃! F : IntermediateField ℚ Qbar, FiniteDimensional ℚ F ∧ layer M F = A := by
  constructor
  · intro h
    obtain ⟨_,_,ab⟩ := CountablyMany.exists_absolute Θ
    obtain ⟨Z,N,disc,le⟩ := FiniteOver.exists_cover ab h
    have : DiscreteTopology Z.ker := Finite.instDiscreteTopology
    have upper := (maximal_true t N).mpr inferInstance
    obtain ⟨F,e⟩ := (intervalIso M).surjective ⟨A,incl,le.trans upper⟩
    have eq : layer M F = A := congrArg Subtype.val e
    refine ⟨F,⟨(finite_iff M F).mp (eq.symm ▸ h),eq⟩,fun D d => ?_⟩
    exact (intervalIso M).injective (Subtype.ext (d.2.trans eq.symm))
  · rintro ⟨F,⟨d,rfl⟩,_⟩
    exact (finite_iff M F).mpr d

theorem base_classification (B : AbelianMotives.Base) :
    let _ := B.ground.large
    ∃ M : Cover B.Θ (.prod GalQ), TrueFrobenius M ∧
      (∀ A : SubField B.L₀, B.Θ.field ≤ A → (FiniteOver B.Θ.field A ↔
        ∃! F : IntermediateField ℚ Qbar, FiniteDimensional ℚ F ∧ layer M F = A)) ∧
      (∀ (Z : Flow) (N : Cover B.Θ Z), N.field ≤ M.field ↔ TotallyDisconnectedSpace Z.ker) ∧
      (∀ p : Nat.Primes, ∀ᵐ x ∂curveLaw B.R.curve p,
        ∃! v : AlgebraicPrime, Realizes B.E.galois B.R.curve x p v ∧
          Compares B.E.toCover M B.R.curve x p v) := by
  let _ := B.ground.large
  have := B.ground.readings
  obtain ⟨M,t,_,orbits⟩ := orbits_on_cover B.R ((cover_iff B.R).mpr B.tied.isMatch)
  exact ⟨M,t,fun _ h => all_finite t h,fun _ => maximal_true t,orbits⟩

end ReturnComparison.Gaussian
