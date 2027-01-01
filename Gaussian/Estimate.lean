import Gaussian.Drift

/-! The relevant number of cells is the size of the image of the actual
inertia subgroup. Surjectivity of the observation is unnecessary. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Cross
open scoped Classical ENNReal

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} {v : AlgebraicPrime}
  {p : Nat.Primes} {x : L.Place} {t : Level GalQ} {z : Z} {j : ℕ}

def observed (hp : v.p.Prime) (t : Level GalQ) : Finset t.Q :=
  (t.q '' (localInertia hp : Set GalQ)).toFinite.toFinset

theorem observed_iff (hp : v.p.Prime) (t : Level GalQ) (b : t.Q) :
    b ∈ observed hp t ↔ ∃ u ∈ localInertia hp, t.q u = b := by
  simp [observed]

theorem observed_one (hp : v.p.Prime) (t : Level GalQ) : 1 ∈ observed hp t :=
  (observed_iff hp t _).mpr ⟨1,one_mem _,map_one _⟩

theorem observed_at (hp : v.p.Prime) (a : Realizes γ c x p v) (t : Level GalQ) (b : t.Q) :
    b ∈ observed hp t ↔ ∃ u ∈ c.stab x, Z.pos u = 0 ∧ t.q (γ u) = b := by
  have e : atPlace γ c x p = localGroup v hp := a.2.choose_spec.1
  rw [observed_iff]
  constructor
  · rintro ⟨g,m,rfl⟩
    change g ∈ slice (localGroup v hp) 0 at m
    rw [← e,read_place] at m
    obtain ⟨u,k,q,rfl⟩ := m
    exact ⟨u,k,by simpa using q,rfl⟩
  · rintro ⟨u,k,q,rfl⟩
    refine ⟨γ u,?_,rfl⟩
    change γ u ∈ slice (localGroup v hp) 0
    rw [← e,read_place]
    exact ⟨u,k,by simpa using q,rfl⟩

variable [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem weight_sum (hp : v.p.Prime) (a : Realizes γ c x p v) (o : Over c p x)
    (m : z ∈ c.stab x) (q : 0 < Z.pos z)
    (w : t.Q → Z) (u : ∀ i ∈ observed hp t,
      w i ∈ c.stab x ∧ Z.pos (w i) = 0 ∧ t.q (γ (w i)) = i) :
    ∑ i ∈ observed hp t, weight c x γ t (z * w i) = (c.κ x).real (level Z (Z.pos z)) := by
  let S (i : t.Q) := packet γ t (z * w i)
  have k (i) (b : i ∈ observed hp t) (y : Z) :
      y ∈ S i ↔ t.q (γ y) = t.q (γ z) * i ∧ Z.pos y = Z.pos z := by
    unfold S
    rw [packet_mem]
    simp only [map_mul,Z.pos_mul,(u i b).2.1,(u i b).2.2,add_zero]
  have d : Set.PairwiseDisjoint (observed hp t : Set t.Q) S := by
    intro i bi l bl ne
    exact disjoint_left.mpr fun y r s => ne
      (mul_left_cancel (((k i bi y).mp r).1.symm.trans ((k l bl y).mp s).1))
  unfold weight
  rw [← measureReal_biUnion_finset (f := S) d (fun _ _ => (packet_compact ..).measurableSet)
    (fun i b => packet_finite o (packet_off _ _ (by simpa [(u i b).2.1] using q.ne')))]
  refine measureReal_congr (eventuallyEqSet_iff.mpr (o.ae_mem.mono fun y hy => ?_))
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨i,b,s⟩
    exact ((k i b y).mp s).2
  · intro r
    change Z.pos y = Z.pos z at r
    have b := (observed_at hp a t (t.q (γ (z⁻¹*y)))).mpr
      ⟨_,mul_mem (inv_mem m) hy,by simp [r],rfl⟩
    exact ⟨_,b,(k _ b y).mpr ⟨by simp,r⟩⟩

theorem packet_estimate [Arith c] (hp : v.p.Prime) (a : Realizes γ c x p v) (o : Over c p x)
    (all : ∀ l : ℕ, 0 < l → (c.κ x).real (level Z (l * Real.log p)) = Real.log p * c.ord p x)
    (m : z ∈ c.stab x) (e : Z.pos z = j * Real.log p) (n : 0 < j)
    (t : Level GalQ) :
    (1 - ((p : ℝ)^j)⁻¹) * weight c x γ t z * (observed hp t).card ≤ Real.log p * c.ord p x ∧
    Real.log p * c.ord p x ≤ (1 + ((p : ℝ)^j)⁻¹) * weight c x γ t z * (observed hp t).card := by
  have q : 0 < Z.pos z := e.symm ▸ mul_pos (Nat.cast_pos.mpr n) (log_pos p)
  have big : 1 < Z.exp z := Real.one_lt_exp_iff.mpr q
  have ep : Z.exp z = (p : ℝ)^j := by rw [Flow.exp,e,Real.exp_nat_mul,exp_log]
  rw [← ep]
  have ex := fun b => (observed_at hp a t b).mp
  choose! w u using ex
  apply reciprocal_bounds (d := fun r : ℕ => (weight c x γ t (z^r))⁻¹)
    (mul_nonneg (log_pos p).le (ord_nonneg c p x)) _ (two_steps o m q γ t) _
    (weight_pos o m (packet_off _ _ q.ne')) (by rw [pow_one])
  apply reciprocal_squeeze (I := observed hp t) (fun l b => weight c x γ t (z^l * w b)) _ big
  · intro l pos
    have ql : 0 < Z.pos (z ^ l) := by rw [Z.pos_pow]; positivity
    rw [weight_sum hp a o (pow_mem m l) ql w u,Z.pos_pow,e,← mul_assoc,← Nat.cast_mul]
    exact all _ (Nat.mul_pos pos n)
  · intro l pos b k
    apply weight_pos o (mul_mem (pow_mem m l) (u b k).1)
    apply packet_off
    rw [Z.pos_mul,(u b k).2.1,add_zero,Z.pos_pow]
    positivity
  · intro b k
    exact shift_cost o m (u b k).1 q (u b k).2.1 γ t

end ReturnComparison.Gaussian
