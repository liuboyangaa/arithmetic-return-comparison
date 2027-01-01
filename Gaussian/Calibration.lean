import Gaussian.Generation

/-! Weak compatibility with fixed zones determines a matching Galois
projection exactly. This is different from proving exactness of the
selected place for any *one* projection. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory ShtukaTheory.ModelOverPrimes MeasureTheory Filter
open GaussianFoundations
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (eventually_inertia_subset)
open GaussianFoundations.Motives.Conductors (Matches)

variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {L : Lin} [World L] [Sheaves L] [Places L]
  {A : Zones L} {p : Nat.Primes}

theorem all_marks {P : AlgebraicPrime → Prop} (loc : AlgebraicPrime.LocConst P)
    (ae : ∀ᵐ x ∂placesOver A.primes p, P (mark A p x)) (v : AlgebraicPrime) (e : v.p = p) :
    P v := by
  have h : ∀ᵐ u ∂AlgebraicPrime.lawAt p, P u := by
    rw [← (mark_distribution A p).map_eq]
    exact (ae_map_iff (mark_measurable A p).aemeasurable loc.measurableSet).mpr ae
  rw [← e, ← AlgebraicPrime.map_haar] at h
  have k := (ae_map_iff (AlgebraicPrime.measurable_smul_const v).aemeasurable
    loc.measurableSet).mp h
  by_contra bad
  have op : IsOpen {g : GalQ | ¬ P (g • v)} := by
    simpa using ((loc.map Not).isLocallyConstant v).isOpen_fiber True
  exact op.measure_ne_zero haar ⟨1, by simpa using bad⟩ k

/-- The condition that every lift at the mark lands in a given subgroup
of a finite quotient can be tested by locally constant sets of marks. -/
theorem loc_lifts (t : Level GalQ) (U : Subgroup t.Q) : AlgebraicPrime.LocConst
    (fun v : AlgebraicPrime => ∀ x, v.IsFrob x → t.q x ∈ U) := by
  have op : IsOpen (t.q.ker : Set GalQ) := t.fibre 1
  have step (u : GalQ) (hu : t.q u = 1) (v : AlgebraicPrime)
      (h : ∀ x, (u • v).IsFrob x → t.q x ∈ U) :
      ∀ x, v.IsFrob x → t.q x ∈ U := by
    intro x hx
    simpa [hu] using h _ (hx.conj u)
  refine ⟨⟨_, op⟩, fun u hu v => propext ⟨step u hu v, fun h => ?_⟩⟩
  exact step u⁻¹ (by rw [map_inv, show t.q u = 1 from hu, inv_one]) (u • v)
    (by rw [inv_smul_smul]; exact h)

/-- A single common motion per marked point on which both projections
have the prescribed weak residue class. -/
def CommonWeak (γ δ : Z →ₜ* GalQ) (A : Zones L) (p : Nat.Primes) : Prop :=
  ∀ᵐ x ∂placesOver A.primes p, ∃ z : Z, ∀ f : GalQ, (mark A p x).IsFrob f →
    f⁻¹ * γ z ∈ Motives.inertia p ∧ f⁻¹ * δ z ∈ Motives.inertia p

theorem central_at (t : Level GalQ) (un : Motives.inertia p ≤ t.q.ker)
    (test : CommonWeak γ δ A p) {a : GalQ} (eq : ∀ z, δ z * a = a * γ z) :
    ∀ f : GalQ, Motives.IsFrobenius p f → t.q f * t.q a = t.q a * t.q f := by
  intro f hf
  obtain ⟨v, e, hv⟩ := (AlgebraicPrime.isFrobenius_iff p.property).mp hf
  refine Subgroup.mem_centralizer_singleton_iff.mp
    (all_marks (A := A) (loc_lifts t (Subgroup.centralizer {t.q a})) ?_ v e _ hv)
  filter_upwards [test] with x hx g hg
  obtain ⟨z, l⟩ := hx
  obtain ⟨u, w⟩ := l g hg
  have i := un u
  have j := un w
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at i j
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  have k := congrArg t.q (eq z)
  rw [map_mul, map_mul, ← i, ← j] at k
  exact k

variable {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c]

theorem weak_projection_unique (h : Matches γ c) (k : Matches δ c)
    (test : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, CommonWeak γ δ A ⟨p, hp⟩) : γ = δ := by
  obtain ⟨a, eq, _⟩ := projection_unique h k
  obtain ⟨_, data⟩ := h.setting c.crosses_total
  apply DFunLike.ext
  intro z
  by_contra ne
  obtain ⟨t, bad⟩ := levels_separate _ _ ne
  let V := (Subgroup.centralizer {t.q a}).comap t.q
  have op : IsOpen (V : Set GalQ) := Subgroup.isOpen_mono (H₁ := t.q.ker)
    (fun x hx => by
      change t.q x ∈ Subgroup.centralizer {t.q a}
      rw [show t.q x = 1 from hx]
      exact one_mem _) (t.fibre 1)
  have top : V = ⊤ := by
    refine large_frobenius_generate data V op ?_
    filter_upwards [test, eventually_inertia_subset ((t.fibre 1).mem_nhds (map_one t.q))]
      with p ok good hp f hf
    have l : Motives.inertia p ≤ t.q.ker := good hp
    change t.q f ∈ Subgroup.centralizer {t.q a}
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (central_at (p := ⟨p,hp⟩) t l (ok hp) eq f hf)
  have m : γ z ∈ V := top.symm ▸ Subgroup.mem_top _
  change t.q (γ z) ∈ Subgroup.centralizer {t.q a} at m
  have e := Subgroup.mem_centralizer_singleton_iff.mp m
  have j := congrArg t.q (eq z)
  rw [map_mul, map_mul, ← e] at j
  exact bad (mul_right_cancel j.symm)

end ReturnComparison.Gaussian
