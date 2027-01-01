import Gaussian.AllFields

/-! From the cofinite degree minus one class to all rational tests.
No unramifiedness at a fixed bad prime will be used. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory
open scoped Classical
namespace Parameters
open Twisted
variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {η : K →+* Qb}
    {u : Spectrum.positive (fieldGroup D η)} {u' : Spectrum.positive (fieldGroup D' η)}
variable {e : D.Z ≃ₜ* D'.Z} {f g : D.Z → ℂ}
open NumberField
open Maass.Legs (mem_primesAbove exists_pnorm_eq_pow)
open scoped Pointwise

theorem rational_norm (s : Test baseQ) : s.v.asIdeal.absNorm = s.p.val := by
  obtain ⟨f,h,l,e⟩ := exists_pnorm_eq_pow (mem_primesAbove.mp s.above)
  have a : f = 1 := le_antisymm (by simpa using l) h
  rw [a,pow_one] at e
  exact e

theorem first_test (s : Test baseQ) :
    ∃ t : Test baseQ, t.p = s.p ∧ t.v = s.v ∧ t.m = 1 := by
  have := s.mx
  obtain ⟨σ,b⟩ := Motives.Arithmetic.exists_frobenius_at s.p.property s.lies
  refine ⟨⟨s.v,s.p,s.P,s.mx,s.lies,s.below,σ⁻¹,fun z => (σ⁻¹).commutes z,1,
    ⟨0,1,by simp,?_⟩,1⟩,rfl,rfl,rfl⟩
  intro z
  have u := s.P.neg_mem (b (σ⁻¹ • z))
  simpa [rational_norm s] using u

theorem first_degree (D : Datum) (s : Test baseQ) (a : s.m = 1) :
    Deg (D.P s.p) s.p (D.gal (s.choice D) * s.σ * (D.gal (s.choice D))⁻¹) (-1) := by
  have b := (s.weil D).2.2
  rw [rational_norm s,a] at b
  obtain ⟨u,v,h,m⟩ := b
  refine ⟨u,v,by simpa using h,fun z => ?_⟩
  have t := m ((D.gal (s.choice D))⁻¹ • z)
  rw [Datum.prime,Ideal.mem_comap] at t
  change D.gal (s.choice D) • _ ∈ D.P s.p at t
  simpa only [mul_smul,smul_sub,smul_pow',smul_inv_smul] using t

theorem collapse (h : Correspondence D baseQ) (k : IsUnitaryRepCharacter f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ s t : Test baseQ, s.p = p → t.v = s.v → t.m = 1 →
      f (s.value D).val = f ((t.value D).val ^ s.m) := by
  let u : Spectrum.positive (fieldGroup D baseQ) := ⟨_,restriction_positive k baseQ⟩
  obtain ⟨_,ρ,w,j⟩ := matrix_form u
  obtain ⟨a,_,l⟩ := h.forms _ _ w
  have b : recording D baseQ u = moments baseQ a := j ▸ reads_unr w l
  have r := tests_rational.mp (Germ.coe_eq.mp (show (↑(fun s : Test baseQ => u.val (s.value D)) :
    Values baseQ) = ↑(fun s : Test baseQ => ((a s.v).map (· ^ s.m)).sum) from b))
  filter_upwards [r] with p m s t v n d
  have z := m (t.power s.m) ((t.prime_unique (n.symm ▸ s.above)).trans v)
  rw [power_value] at z
  refine (m s v).trans (Eq.trans ?_ z.symm)
  simp [Test.power,n,d]

end Parameters
end ReturnComparison.Gaussian
