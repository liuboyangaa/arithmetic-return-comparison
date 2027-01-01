import Gaussian.Aggregate

/-! A canonical measured fibre. Transport under conjugacy preserves
normalized inertia Haar and is independent of all lifts. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Set
open scoped Classical

variable {v w : AlgebraicPrime} {a : GalQ} (hp : v.p.Prime) (hq : w.p.Prime)

def inertiaMove (ha : a • v = w) : localInertia hp ≃ₜ* localInertia hq where
  toFun i := ⟨a*i.val*a⁻¹,(conj_inertia hp hq).mpr ha _ i.property⟩
  invFun i := ⟨a⁻¹*i.val*(a⁻¹)⁻¹,(conj_inertia hq hp).mpr
    (inv_smul_eq_iff.mpr ha.symm) _ i.property⟩
  left_inv i := Subtype.ext (by simp [mul_assoc])
  right_inv i := Subtype.ext (by simp [mul_assoc])
  map_mul' i k := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem inertia_transport (ha : a • v = w) :
    MeasurePreserving (inertiaMove hp hq ha) (inertiaHaar hp) (inertiaHaar hq) := by
  have me : Measurable (inertiaMove hp hq ha) := (inertiaMove hp hq ha).continuous.measurable
  have : IsProbabilityMeasure ((inertiaHaar hp).map (inertiaMove hp hq ha)) :=
    (Measure.isProbabilityMeasure_map_iff me.aemeasurable).mpr inferInstance
  have := (inertiaMove hp hq ha).isHaarMeasure_map (inertiaHaar hp)
  exact ⟨me,Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

def cosetLaw (j : ℕ) : Measure GalQ :=
  (inertiaHaar hp).map (fun i => v.frob ^ j * i.val)

instance coset_probability (j : ℕ) : IsProbabilityMeasure (cosetLaw hp j) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem coset_any {j : ℕ} {g : GalQ} (k : g ∈ slice (localGroup v hp) j) :
    (inertiaHaar hp).map (fun i => g * i.val) = cosetLaw hp j := by
  let l : localInertia hp := ⟨_,same_degree (frob_slice hp j) k⟩
  rw [cosetLaw]
  conv_rhs =>
    rw [← map_mul_left_eq_self (inertiaHaar hp) l,
      Measure.map_map (by fun_prop) (measurable_const_mul _)]
  congr 1
  funext y
  simp [l, ← mul_assoc]

theorem coset_transport (j : ℕ) (ha : a • v = w) :
    (inertiaHaar hp).map (fun i => spreadElement hp j (a,i)) = cosetLaw hq j := by
  have k := conjugate_all hp hq ha (frob_slice hp j)
  rw [← coset_any hq k]
  have m := inertia_transport hp hq ha
  conv_rhs => rw [← m.map_eq,Measure.map_map (by fun_prop) m.measurable]
  congr 1
  funext y
  change a * (v.frob ^ j * y.val) * a⁻¹ = a * v.frob ^ j * a⁻¹ * (a * y.val * a⁻¹)
  group

theorem coset_carried (j : ℕ) :
    ∀ᵐ g ∂cosetLaw hp j, g ∈ slice (localGroup v hp) j := by
  rw [cosetLaw]
  exact (ae_map_iff (by fun_prop) (all_residues_compact hp j).measurableSet).mpr
    (Filter.Eventually.of_forall fun i => from_inertia (frob_slice hp j) i.property)

end ReturnComparison.Gaussian
