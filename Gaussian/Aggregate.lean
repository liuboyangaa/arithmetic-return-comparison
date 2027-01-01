import Gaussian.Central

/-! A uniqueness principle for the two central measures: one clock at
each observation and all open permutation traces suffice. The density
of Frobenius labels is not postulated. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (Energy Spectrum Riemann)
open GaussianFoundations.Motives.Conductors (Setting Matches)
open scoped Classical

variable {μ ν : Measure GalQ} {v : AlgebraicPrime} {Z : Flow} {E : Energy Z} {κ : Measure Z}
  {S : Spectrum Z} {γ : Z →ₜ* GalQ} {j : ℕ} {t : Level GalQ}

theorem class_eq_of_mem {x y : GalQ} (m : y ∈ classAt t x) : classAt t x = classAt t y := by
  obtain ⟨a,e⟩ := m
  ext u
  constructor
  · rintro ⟨b,k⟩
    refine ⟨a⁻¹ * b,?_⟩
    have h := e.symm.trans k
    simp only [map_mul,map_inv] at h ⊢
    rw [show t.q y = (t.q a)⁻¹ * (t.q b * t.q u * (t.q b)⁻¹) * t.q a from by
      rw [← h]; group]
    group
  · rintro ⟨b,k⟩
    refine ⟨a*b,?_⟩
    simp only [map_mul,map_inv] at e k ⊢
    rw [e,k]
    group

theorem clock_comparison [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Set GalQ} (m : Clock t X Y)
    (a : ∀ᵐ z ∂μ, m.c z = m.b) (b : ∀ᵐ z ∂ν, m.c z = m.b)
    (tr : ∀ H : Subgroup GalQ, IsOpen (H : Set GalQ) →
      (∫ z, fixedCount H z ∂μ) = ∫ z, fixedCount H z ∂ν)
    (x : GalQ) : μ (classAt t x) = ν (classAt t x) := by
  by_cases r : ∃ y ∈ classAt t x, m.c y = m.b
  · obtain ⟨y,k,e⟩ := r
    rw [class_eq_of_mem k]
    have h := class_mass m (x := y) (u := id) (v := id) e a b tr
    have ms := (class_open t y).measurableSet
    simp only [id,integral_indicator_const (1 : ℝ) ms,smul_eq_mul,mul_one] at h
    simpa using congrArg ENNReal.ofReal h
  · have q (ρ : Measure GalQ) (s : ∀ᵐ z ∂ρ, m.c z = m.b) : ρ (classAt t x) = 0 :=
      by simpa [ae_iff] using (show ∀ᵐ z ∂ρ, z ∉ classAt t x from s.mono fun z h k => r ⟨z,k,h⟩)
    rw [q _ a,q _ b]

theorem raw_central [Riemann] (data : Setting E κ S γ) (sur : Function.Surjective γ)
    (p j : ℕ) : Central ((atDegree κ p j).map γ) := by
  intro a
  obtain ⟨b,rfl⟩ := sur a
  have me : Measurable γ := γ.continuous.measurable
  rw [Measure.map_map (by fun_prop) me,atDegree,GaussianFoundations.Motives.Conductors.slice]
  conv_rhs =>
    rw [← data.crosses.conj b,Measure.restrict_map (by fun_prop)
      (Z.measurable_pos (.singleton _)),Measure.map_map me (by fun_prop)]
  congr 1
  · funext z
    simp
  · congr 1
    ext
    simp

theorem aggregate_law [Riemann] (data : Setting E κ S γ) (sur : Function.Surjective γ)
    (hp : v.p.Prime) (n : 0 < j) :
    (atDegree κ v.p j).map γ = ENNReal.ofReal (Real.log v.p) • spreadMeasure hp j := by
  have := data.finite hp n
  have fin : IsFiniteMeasure (ENNReal.ofReal (Real.log v.p) • spreadMeasure hp j) :=
    ⟨by simp⟩
  refine central_ext (raw_central data sur _ _) (fun a => ?_) fun t => ?_
  · rw [Measure.map_smul _ (by fun_prop),spread_invariant]
  obtain ⟨m⟩ := local_clocks hp t j n
  refine clock_comparison m ?_ ?_ (trace_law data hp n)
  · have me : Measurable γ := γ.continuous.measurable
    apply (ae_map_iff me.aemeasurable (m.fibre m.b).measurableSet).mpr
    filter_upwards [Measure.support_mem_ae] with z hz
    obtain ⟨u,h,a,e⟩ := (somewhere_iff hp).mp (support_somewhere data hp n hz)
    rw [e]
    simp [mul_comm,m.onX u h]
  · apply Measure.ae_smul_measure
    apply (ae_map_iff (spread_cont hp j).measurable.aemeasurable
      (m.fibre m.b).measurableSet).mpr
    refine Filter.Eventually.of_forall fun y => ?_
    have e := m.onY _ (from_inertia (frob_slice hp j) y.2.property)
    unfold spreadElement
    rw [map_mul,map_mul,e,map_inv]
    simp [mul_comm]

open GaussianFoundations

theorem gaussian_law {L : Lin} [World L] [Sheaves L] [Places L]
    {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]
    (h : Matches γ c) (hp : v.p.Prime) (n : 0 < j) :
    (atDegree c.κTotal v.p j).map γ =
      ENNReal.ofReal (Real.log v.p) • spreadMeasure hp j := by
  have := Zeros.riemann Main.riemann
  obtain ⟨_,data⟩ := h.setting c.crosses_total
  exact aggregate_law data (matches_onto h) hp n

end ReturnComparison.Gaussian
