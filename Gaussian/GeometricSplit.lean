import Gaussian.Relative
import GaussianModel.QuaternionForms.Cone.ExplicitFormula.MutuallySingular

/-! No pointwise crossing or mark is assumed on a geometric split.
The period and measure are those of QuaternionForms.Cone.Splits. -/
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

theorem split_length (s : Splits κ D μ) (p : Nat.Primes) :
    Z.HasLength (D p) (Real.log p) := by
  refine ⟨log_prime_pos p, ?_, fun z m => ?_⟩
  · exact (s.periods p).ge (AddSubgroup.mem_zmultiples _)
  · obtain ⟨n,h⟩ := (s.periods p).le ⟨z,m,rfl⟩
    exact ⟨n,by simpa using h.symm⟩

theorem split_formula (s : Splits κ D μ) (p : Nat.Primes) (n : 0 < j) :
    atDegree κ p j = conjMean (atDegree (μ p) p j) := by
  simpa only [atDegree,Motives.Conductors.slice,Int.cast_natCast] using
    s.restrict_prime p (n := j) (by omega)

def along (γ : Z →ₜ* GalQ) (H : Subgroup Z) (p : ℕ) :=
  integralReturns (motion γ) H (Real.log p)

theorem along_iff {H : Subgroup Z} {n : ℤ} {g : GalQ} {l : ℕ} :
    g ∈ slice (along γ H l) n ↔
    ∃ z ∈ H, Z.pos z = (n : ℝ) * Real.log l ∧ γ z = g :=
  read_slice (motion γ) _ _ _ _

theorem split_mem (s : Splits κ D μ) (p : Nat.Primes) (j : ℕ) :
    ∀ᵐ z ∂atDegree (μ p) p j, γ z ∈ slice (along γ (D p) p) j := by
  filter_upwards [ae_restrict_of_ae (s.mem p),
    ae_restrict_mem (measurableSet_singleton _ |>.preimage Z.continuous_pos.measurable)]
    with z m t
  exact along_iff.mpr ⟨z,m.1,by simpa using t,rfl⟩

theorem split_carry (sur : Function.Surjective γ) (s : Splits κ D μ) (p : Nat.Primes) (n : 0 < j) :
    ∀ᵐ z ∂atDegree κ p j, γ z ∈ saturation (slice (along γ (D p) p) j) := by
  have := s.sigmaFinite
  have : SFinite (atDegree (μ p) p j) := by unfold atDegree Motives.Conductors.slice; infer_instance
  rw [split_formula s p n, conjMean]
  have l := split_length s p
  let m := marked γ sur (D p) (s.closed _) _ l.mem l.dvd
  have c : MeasurableSet {z | γ z ∈ saturation (slice (along γ (D p) p) j)} :=
    (compact_saturation (m.compact_slice j)).measurableSet.preimage γ.continuous.measurable
  apply (ae_map_iff (by fun_prop) c).mpr
  apply (Measure.ae_prod_iff_ae_ae (c.preimage (by fun_prop))).mpr
  refine Eventually.of_forall fun x => ?_
  filter_upwards [split_mem (γ := γ) s p j] with z h
  exact ⟨_,h,γ x,by simp⟩

theorem split_support (s : Splits κ D μ) (p : Nat.Primes) (n : 0 < j)
    {u : Z} (m : u ∈ D p) (e : Z.pos u = j * Real.log p) :
    ∃ x : Z, x * u * x⁻¹ ∈ (atDegree κ p j).support := by
  have := s.sigmaFinite
  have : SFinite (atDegree (μ p) p j) := by unfold atDegree Motives.Conductors.slice; infer_instance
  have w : ∀ᵐ z ∂atDegree κ p j, z ∈ (atDegree κ p j).support := Measure.support_mem_ae
  rw [split_formula s p n, conjMean] at w ⊢
  obtain ⟨x,h⟩ := (Measure.ae_ae_of_ae_prod (ae_of_ae_map (by fun_prop) w)).exists
  refine ⟨x, ?_⟩
  have l := split_length s p
  have ne : u ≠ 1 := by rintro rfl; simp [n.ne',l.pos.ne',-Real.log_eq_zero] at e
  refine (Measure.isClosed_support.preimage (f := fun z : Z => x * z * (x : Z)⁻¹)
    (by fun_prop)).closure_subset (mem_closure_iff_nhds.mpr fun N hN => ?_)
  have near : ∀ᶠ z in 𝓝 u, |Z.pos (u⁻¹ * z)| < Real.log p :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using l.pos)
  have lot := (Measure.mem_support_iff_forall u).mp (s.support m ne) _ (near.and hN)
  obtain ⟨y,⟨small,yn⟩,step,hy⟩ := ((frequently_ae_mem_iff.mpr lot.ne').and_eventually
    ((ae_imp_of_ae_restrict h).and (s.mem p))).exists
  have short := l.short _ (mul_mem (inv_mem m) hy.1) small
  exact ⟨y,yn,step (by change Z.pos y = _; simp at short; linarith)⟩

end ReturnComparison.Gaussian
