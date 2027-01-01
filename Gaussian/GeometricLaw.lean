import Gaussian.SplitReconstruction

/-! Haar rigidity on a single geometric fibre. The group law and
the mass are kept separate from the input of right invariance. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

theorem measure_on_coset (hp : v.p.Prime) {ν : Measure GalQ} [IsFiniteMeasure ν]
    (carry : ∀ᵐ g ∂ν, g ∈ slice (localGroup v hp) j)
    (inv : ∀ i : localInertia hp, ν.map (· * i.val) = ν) :
    ν = ν univ • cosetLaw hp j := by
  ext U m
  let F (x : GalQ × localInertia hp) := x.1 * x.2.val
  have h : MeasurableSet (F ⁻¹' U) := (show Measurable F by unfold F; fun_prop) m
  calc
    ν U = (ν.prod (inertiaHaar hp)) (F ⁻¹' U) := by
      rw [Measure.prod_apply_symm h]
      have e (i : localInertia hp) : ν ((fun x => (x,i)) ⁻¹' (F ⁻¹' U)) = ν U := by
        conv_rhs => rw [← inv i,Measure.map_apply (by fun_prop) m]
        rfl
      simp [e]
    _ = (ν univ • cosetLaw hp j) U := by
      rw [Measure.prod_apply h,Measure.smul_apply,smul_eq_mul,mul_comm,
        ← lintegral_const (μ := ν)]
      apply lintegral_congr_ae
      filter_upwards [carry] with g b
      rw [← coset_any hp b,Measure.map_apply (by fun_prop) m]
      rfl

theorem split_total (data : Setting E κ S γ) (s : Splits κ D μ)
    (p : Nat.Primes) (n : 0 < j) :
    (atDegree (μ p) p j).map γ univ = ENNReal.ofReal (Real.log p) := by
  have := Zeros.riemann Main.riemann
  have := s.sigmaFinite
  have : SFinite (atDegree (μ p) p j) := by unfold atDegree Motives.Conductors.slice; infer_instance
  have a := Motives.Conductors.slice_univ (Zeros.IsFull.out data.crosses data.gives)
    p.property n
  rw [show Motives.Conductors.slice κ p j = _ from split_formula s p n,conjMean,
    Measure.map_apply (by fun_prop) .univ, preimage_univ, ← univ_prod_univ,Measure.prod_prod,
    measure_univ,one_mul] at a
  rw [Measure.map_apply (show Measurable γ from γ.continuous.measurable) .univ,preimage_univ]
  exact a

theorem split_exact (data : Setting E κ S γ) (s : Splits κ D μ) (n : 0 < j)
    (m : Carries γ (D p) p v)
    (inv : ∀ z ∈ D p, Z.pos z = 0 →
      ((atDegree (μ p) p j).map γ).map (· * γ z) = (atDegree (μ p) p j).map γ) :
    (atDegree (μ p) p j).map γ = ENNReal.ofReal (Real.log p) • sliceKernel j v := by
  obtain ⟨_,hp,e,_⟩ := m
  have k := split_total data s p n
  have : IsFiniteMeasure ((atDegree (μ p) p j).map γ) := ⟨by simp [k]⟩
  rw [kernel_eq j hp,← k]
  refine measure_on_coset hp ?_ fun i => ?_
  · apply (ae_map_iff γ.continuous.measurable.aemeasurable
      (all_residues_compact hp j).measurableSet).mpr
    rw [← e]
    exact split_mem s p j
  · have h : i.val ∈ slice (along γ (D p) p) 0 := by rw [e]; exact i.property
    obtain ⟨z,b,t,a⟩ := along_iff.mp h
    rw [← a]
    exact inv z b (by simpa using t)

end ReturnComparison.Gaussian
