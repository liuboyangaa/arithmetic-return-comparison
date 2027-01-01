import Gaussian.Positive
import GaussianModel.Foundations.Motives.Conductors.CrossingMeasures

/-! From the source's conductor setting to hit tests for arbitrary open
subgroups, via positivity rather than an unramified fixed-sheet count. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory MulAction
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (Energy Spectrum Riemann)
open GaussianFoundations.Motives.Conductors (Setting exists_fixed reciprocal_field)
open GaussianFoundations.Statement (Hecke)

variable {v : AlgebraicPrime} {Z : Flow} {E : Energy Z} {κ : Measure Z}
  {S : Spectrum Z} {γ : Z →ₜ* GalQ} {j : ℕ}

abbrev atDegree (κ : Measure Z) (p j : ℕ) :=
  GaussianFoundations.Motives.Conductors.slice κ p j

theorem transfer_hit [Riemann] (data : Setting E κ S γ)
    (hp : v.p.Prime) (pos : 0 < j) (X : Set GalQ)
    (carry : ∀ᵐ z ∂atDegree κ v.p j, γ z ∈ saturation X)
    (U : Subgroup GalQ) (op : IsOpen (U : Set GalQ))
    (hit : Hits (slice (localGroup v hp) j) U) : Hits X U := by
  obtain ⟨F, _, rfl⟩ := exists_fixed op
  have nz := ramified_positive hp pos F hit
  have eq := data.terms (reciprocal_field F) (Hecke.primitive_of_top _ rfl) Hecke.one_t hp pos
  by_contra neg
  have zero : (fun z => ((fixedBy (GalQ ⧸ F.fixingSubgroup) (γ z)).ncard : ℂ))
      =ᵐ[atDegree κ v.p j] fun _ => 0 := by
    filter_upwards [carry] with z hz
    obtain ⟨x, hx, a, e⟩ := hz
    have empty : fixedBy (GalQ ⧸ F.fixingSubgroup) (γ z) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => neg ?_
      have h : γ z • y = y := hy
      rw [e, mul_smul, mul_smul] at h
      exact (hits_iff_fixed _ _).mpr ⟨x, hx, a⁻¹ • y, (inv_smul_eq_iff.mpr h.symm).symm⟩
    simp [empty]
  have vanish : (1 : Hecke F).mangoldt (v.p ^ j) = 0 :=
    eq.symm.trans ((integral_congr_ae zero).trans (by simp))
  simp [vanish] at nz

/-- The analytic input is only the source setting and concentration of the
time slice on the selected stabilizer's conjugacy saturation. -/
theorem from_setting [Riemann] (data : Setting E κ S γ)
    (hp : v.p.Prime) (D : Returns GalQ) (first : (slice D 1).Nonempty)
    (sel : ∀ x ∈ slice D 1, v.IsFrob x) (k : ∀ n, IsCompact (slice D n))
    (carry : ∀ j : ℕ, 0 < j → ∀ᵐ z ∂atDegree κ v.p j, γ z ∈ saturation (slice D j)) :
    D = localGroup v hp := by
  apply (return_criterion hp D first sel k).mpr
  intro t
  exact ⟨Nat.card t.Q, Nat.card_pos, dvd_rfl,
    transfer_hit data hp Nat.card_pos _ (carry _ Nat.card_pos)⟩

end ReturnComparison.Gaussian
