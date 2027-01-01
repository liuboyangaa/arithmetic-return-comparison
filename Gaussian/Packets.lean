import Gaussian.Balance

/-! Contact on an entire finite observation cell at a specified time.
The actual crossing measure is taken before quotienting. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open scoped Classical Pointwise ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
  {p : Nat.Primes} {x : L.Place} {t : Level GalQ} {z u : Z}

def packet (γ : Z →ₜ* GalQ) (t : Level GalQ) (z : Z) : Set Z :=
  γ ⁻¹' block t (t.q (γ z)) ∩ level Z (Z.pos z)

theorem packet_mem {w : Z} :
    w ∈ packet γ t z ↔ t.q (γ w) = t.q (γ z) ∧ Z.pos w = Z.pos z := Iff.rfl

theorem packet_compact (γ : Z →ₜ* GalQ) (t : Level GalQ) (z : Z) :
    IsCompact (packet γ t z) :=
  (isCompact_level _).inter_left ((block_clopen _ _).isClosed.preimage γ.continuous)

theorem packet_mul (γ : Z →ₜ* GalQ) (t : Level GalQ) (z u : Z) :
    packet γ t z * packet γ t u ⊆ packet γ t (z*u) := by
  apply mul_subset_iff.mpr
  simp only [packet_mem, map_mul, Z.pos_mul]
  rintro _ ⟨e,h⟩ _ ⟨f,k⟩
  rw [e,h,f,k]
  exact ⟨rfl,rfl⟩

theorem packet_inv (γ : Z →ₜ* GalQ) (t : Level GalQ) (z : Z) :
    (packet γ t z)⁻¹ = packet γ t z⁻¹ := by
  ext w
  simp [packet_mem,inv_eq_iff_eq_inv,neg_eq_iff_eq_neg]

theorem packet_off (γ : Z →ₜ* GalQ) (t : Level GalQ) (e : Z.pos z ≠ 0) :
    1 ∉ packet γ t z := fun h => e (by simpa using ((packet_mem.mp h).2).symm)

theorem packet_other (e : t.q (γ z) ≠ 1) : 1 ∉ packet γ t z :=
  fun h => e (by simpa using ((packet_mem.mp h).1).symm)

variable [MovingDivisors c] [Graphs c] [GraphBoxes c]

def weight (c : GaussianFoundations.Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]
    (x : L.Place) (γ : Z →ₜ* GalQ) (t : Level GalQ) (z : Z) : ℝ :=
  (c.κ x).real (packet γ t z)

theorem packet_finite (o : Over c p x) (n : 1 ∉ packet γ t z) :
    c.κ x (packet γ t z) ≠ ∞ :=
  (o.radon.finite (packet_compact ..) (subset_compl_singleton_iff.mpr n)).ne

theorem weight_pos (o : Over c p x) (m : z ∈ c.stab x) (n : 1 ∉ packet γ t z) :
    0 < weight c x γ t z := by
  refine ENNReal.toReal_pos (ne_of_gt ?_) (packet_finite o n)
  have near : ∀ᶠ w in 𝓝 z, |Z.pos (z⁻¹ * w)| < Real.log p :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using log_pos p)
  have b : γ ⁻¹' block t (t.q (γ z)) ∈ 𝓝 z :=
    ((t.fibre _).preimage γ.continuous).mem_nhds rfl
  apply o.pos m (fun e => n (e ▸ (show z ∈ packet γ t z from ⟨rfl,rfl⟩)))
  filter_upwards [near,b] with w l h k
  exact ⟨h,by
    have a := o.length.short _ (mul_mem (inv_mem m) k) l
    rw [Z.pos_mul,Z.pos_inv] at a
    change Z.pos w = Z.pos z
    linarith⟩

theorem weight_inv (o : Over c p x) (γ : Z →ₜ* GalQ) (t : Level GalQ) (z : Z) :
    weight c x γ t z⁻¹ * Z.exp z = weight c x γ t z := by
  unfold weight
  rw [← packet_inv]
  exact o.real_inv (show packet γ t z ⊆ level Z (Z.pos z) from inter_subset_right)

theorem weight_mul [Arith c] (o : Over c p x) (m : z ∈ c.stab x) (k : u ∈ c.stab x)
    (a : 1 ∉ packet γ t z) (b : 1 ∉ packet γ t u) (d : 1 ∉ packet γ t (z*u)) :
    (weight c x γ t (z*u))⁻¹ ≤ (weight c x γ t z)⁻¹ + (weight c x γ t u)⁻¹ / Z.exp z := by
  have pz := weight_pos o m a
  have pu := weight_pos o k b
  have sub := packet_mul γ t z u
  have h := (binomial c).mul o.toIsLocal.toIsLimit
    (packet_compact ..) (packet_compact ..) a b (fun i => d (sub i)) (Z.exp_pos z)
    (fun _ i => (congrArg Real.exp (packet_mem.mp i).2).ge)
    (mul_inv_cancel₀ pz.ne').ge (mul_inv_cancel₀ pu.ne').ge
  have := Z.exp_pos z
  grw [measureReal_mono sub (packet_finite o d)] at h
  exact (inv_le_iff_one_le_mul₀' (weight_pos o (mul_mem m k) d)).mpr h

end ReturnComparison.Gaussian
