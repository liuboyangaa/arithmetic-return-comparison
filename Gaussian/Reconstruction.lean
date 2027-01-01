import Gaussian.Concentration
import Gaussian.Support

/-! Reconstruction on the actual Gaussian stabilizer.

The support argument refines the proof of AllPrimes in
GaussianModel.Foundations.Motives.Conductors.Main. We keep support
membership before any projection modulo the global inertia subgroup.
-/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology
open GaussianFoundations GaussianFoundations.Cross
open GaussianFoundations.Motives.Conductors (Setting)

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L]
  {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ} {x : L.Place}
  {p : ℕ} {v w : AlgebraicPrime}

def Realizes (γ : Z →ₜ* GalQ) (c : GaussianFoundations.Curve L Z)
    (x : L.Place) (p : ℕ) (v : AlgebraicPrime) : Prop :=
  v.p = p ∧ ∃ hp : v.p.Prime,
    atPlace γ c x p = localGroup v hp ∧
    (c.stab x).map (motion γ) = (localGroup v hp).map (scale GalQ (Real.log p))

theorem realizes_unique (a : Realizes γ c x p v) (b : Realizes γ c x p w) : v = w := by
  obtain ⟨_, hv, av, _⟩ := a
  obtain ⟨_, hw, aw, _⟩ := b
  have m := (local_first hv).mpr (AlgebraicPrime.isFrob_frob hv)
  have n := m
  rw [← av, aw] at n
  exact fixed_unique (positive_ne_one hv one_pos (by simpa using m : v.frob ∈
    slice (localGroup v hv) ((1 : ℕ) : ℤ))) (local_fixed hv m) (local_fixed hw n)

theorem first_of_realizes (a : Realizes γ c x p v) :
    ∀ z ∈ c.stab x, Z.pos z = Real.log p → v.IsFrob (γ z) := by
  obtain ⟨_, hp, h, _⟩ := a
  intro z m e
  apply (local_first hp).mp
  rw [← h]
  exact (read_place _ _).mpr ⟨z, m, by simpa using e, rfl⟩

theorem select_from_positive {D : Returns GalQ} (first : (slice D 1).Nonempty)
    (law : ∀ j : ℕ, 0 < j → ∀ g ∈ slice D j, Somewhere p j g) :
    ∃ v : AlgebraicPrime, v.p = p ∧ ∀ g ∈ slice D 1, v.IsFrob g := by
  have one (g) (h : g ∈ slice D 1) : ∃ u : AlgebraicPrime, u.p = p ∧ u.IsFrob g := by
    obtain ⟨u, e, hp, k⟩ := law 1 one_pos g (by simpa using h)
    exact ⟨u, e, (local_first hp).mp (by simpa using k)⟩
  obtain ⟨f, mf⟩ := first
  obtain ⟨v, ev, hv⟩ := one f mf
  refine ⟨v, ev, fun g mg => ?_⟩
  obtain ⟨w, ew, hw⟩ := one g mg
  have eq := same_frob_place hv hw (ew.trans ev.symm) mf mg (by rwa [ev])
  exact eq.symm ▸ hw

variable [MovingDivisors c] [Graphs c] [GraphBoxes c] {κ : Measure Z}
  {S : Zeros.Spectrum Z}

theorem realizes_of_first [Zeros.Riemann] (data : Setting c.square.energy κ S γ)
    (sur : Function.Surjective γ) (hp : p.Prime)
    (l : Z.HasLength (c.stab x) (Real.log p)) (e : v.p = p)
    (sel : ∀ z ∈ c.stab x, Z.pos z = Real.log p → v.IsFrob (γ z)) :
    Realizes γ c x p v := by
  subst p
  have eq := at_place_eq data sur hp l sel
  refine ⟨rfl, hp, eq, ?_⟩
  rw [← eq]
  exact (reassemble (motion γ) _ _ l.dvd).symm

theorem unique_at_support [Zeros.Riemann] (data : Setting c.square.energy κ S γ)
    (sur : Function.Surjective γ) (hp : p.Prime)
    (l : Z.HasLength (c.stab x) (Real.log p))
    (sub : ∀ j : ℕ, 0 < j → ∀ u ∈ c.stab x, Z.pos u = j * Real.log p →
      u ∈ (atDegree κ p j).support) :
    ∃! v : AlgebraicPrime, Realizes γ c x p v := by
  let M := marked γ sur (c.stab x) (c.isClosed_stab x) _ l.mem l.dvd
  have law (j : ℕ) (pos : 0 < j) (g) (hg : g ∈ slice (atPlace γ c x p) j) :
      Somewhere p j g := by
    obtain ⟨u, m, e, rfl⟩ := (read_place _ _).mp hg
    have b := AlgebraicPrime.base_p (.inr hp)
    have h : (AlgebraicPrime.base p).p.Prime := by rwa [b]
    have k := sub j pos u m (by simpa using e)
    rw [← b] at k ⊢
    exact support_somewhere data h pos k
  obtain ⟨v, e, sel⟩ := select_from_positive M.first_label law
  have a := realizes_of_first data sur hp l e fun z m t =>
    sel _ ((read_place _ _).mpr ⟨z, m, by simpa using t, rfl⟩)
  exact ⟨v, a, fun _ k => realizes_unique k a⟩

variable [LocalCrossings c]

theorem stabilizer_support (c : GaussianFoundations.Curve L Z)
    [MovingDivisors c] [Graphs c] [GraphBoxes c] [LocalCrossings c] :
    ∀ᵐ x : L.Place, ∀ p : ℕ, Z.HasLength (c.stab x) (Real.log p) →
    ∀ j : ℕ, 0 < j → ∀ u ∈ c.stab x, Z.pos u = j * Real.log p →
      u ∈ (atDegree c.κTotal p j).support := by
  have all (p j : ℕ) :
      ∀ᵐ x, ∀ᵐ z ∂c.κ x, Z.pos z = j * Real.log p →
        z ∈ (atDegree c.κTotal p j).support :=
    Measure.ae_ae_of_ae_bind c.measurable_κ.aemeasurable
      (ae_imp_of_ae_restrict (s := Z.pos ⁻¹' {j * Real.log p}) Measure.support_mem_ae)
  filter_upwards [c.isLocal, ae_all_iff.mpr fun p => ae_all_iff.mpr (all p)]
    with x loc hx p l j pos u m e
  have ne : u ≠ 1 := by rintro rfl; simp [pos.ne', l.pos.ne'] at e
  have hu := (loc.support ne).mpr m
  refine Measure.isClosed_support.closure_subset (mem_closure_iff_nhds.mpr fun N hN => ?_)
  have near : ∀ᶠ z in 𝓝 u, |Z.pos (u⁻¹ * z)| < Real.log p :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using l.pos)
  have lot := (Measure.mem_support_iff_forall u).mp hu _
    ((near.and (eventually_ne_nhds ne)).and hN)
  obtain ⟨y, ⟨⟨small, ny⟩, yn⟩, step, hy⟩ := ((frequently_ae_mem_iff.mpr lot.ne').and_eventually
    ((hx p j).and Measure.support_mem_ae)).exists
  have short := l.short _ (mul_mem (inv_mem m) ((loc.support ny).mp hy)) small
  exact ⟨y, yn, step (by simp at short; linarith)⟩

end ReturnComparison.Gaussian
