import Gaussian.ResidueField
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.KummerExtensionTrivial

/-! A splitting-density proof of the power criterion. The target field
need not be Galois. All roots of unity used to compare residue choices
are supplied by a single primitive root in the target field. -/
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

open GeneralLinearForms.Proofs₂.LocalGlobalPowers GeneralLinearForms.ConverseTheoremPreliminaries

theorem integral_power [Algebra K E] {ζ : E} {x : 𝓞 K} (a : DenseLifts) (h : 0 < n)
    (z : IsPrimitiveRoot ζ n)
    (b : ∀ᶠ v : Pl K in cofinite, ∃ t : 𝓞 K, t ^ n - x ∈ v.asIdeal) :
    ∃ y : E, y ^ n = algebraMap K E x := by
  let j := (IsAlgClosed.lift : E →ₐ[ℚ] Qb).toRingHom
  let i := j.comp (algebraMap K E)
  let f := RingOfIntegers.mapRingHom i
  let g := RingOfIntegers.mapRingHom j
  let Z : 𝓞 E := ⟨ζ,z.isIntegral h⟩
  have prim : IsPrimitiveRoot (g Z) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (z.map_of_injective j.injective)
  obtain ⟨w,e⟩ := IsAlgClosed.exists_pow_nat_eq (f x).val h
  let y : 𝓞 Qb := ⟨w,IsIntegral.of_pow h (by rw [e]; exact (f x).2)⟩
  have c : y ^ n = f x := RingOfIntegers.ext e
  have r : Resides j y := by
    filter_upwards [Maass.Legs.eventually_primesAbove.mpr b] with p m P mx l
    obtain ⟨v,d⟩ := exists_below (p := p) i mx l
    obtain ⟨t,k⟩ := m v (by rw [Maass.Legs.mem_primesAbove,d,map_natCast]; exact l)
    have h' : f (t ^ n - x) ∈ P := (d _).mp k
    rw [map_sub,map_pow,← c] at h'
    obtain ⟨u,_,m⟩ := root_eq h prim mx.isPrime (s := y) (t := f t)
      (by simpa only [neg_sub] using P.neg_mem h')
    refine ⟨Z ^ u * RingOfIntegers.mapRingHom (algebraMap K E) t,?_⟩
    rw [map_mul,map_pow]
    exact m
  obtain ⟨u,l⟩ := (residue_field a).mp r
  refine ⟨u,j.injective ?_⟩
  rw [map_pow]
  exact congrArg Subtype.val (show g u ^ n = f x from l.symm ▸ c)

end WeilDescent.Arithmetic
end ReturnComparison.Gaussian
