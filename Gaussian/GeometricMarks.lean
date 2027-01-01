import Gaussian.Completion

/-! The intrinsic mark is forced even among maps that do not claim
to preserve the prime, the clock, or the return probabilities. -/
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

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

theorem geometric_stabilizer {z : Z} : z ∈ o.D ↔ z • o = o := by
  constructor
  · exact fun m => Place.ext fun a => (Place.smul_apply ..).trans (o.mem_D.mp m a)
  · exact fun h => o.mem_D.mpr fun a =>
      (Place.smul_apply (o := o) (σ := z) a).symm.trans (by rw [h])

theorem carries_fixed {H : Subgroup Z} (m : Carries γ H p v) {z : Z} (h : z ∈ H) :
    γ z • v = v := by
  obtain ⟨_,hp,_,e⟩ := m
  obtain ⟨⟨a,g⟩,k,eq⟩ := e.le (show motion γ z ∈ H.map (motion γ) from ⟨z,h,rfl⟩)
  have ee : g = γ z := congrArg Prod.snd eq
  exact ee ▸ local_fixed hp (j := a.toAdd) k

theorem detects_mark (m : Carries γ o.D p v) {w : AlgebraicPrime}
    (h : ∀ z ∈ o.D, γ z • w = w) : v = w := by
  obtain ⟨e,hp,a,_⟩ := m
  have f := frob_slice hp 1
  have b := f
  rw [← a] at b
  obtain ⟨z,k,_,r⟩ := along_iff.mp b
  exact fixed_unique (positive_ne_one hp one_pos f) (local_fixed hp f) (r ▸ h z k)

theorem marks_move {z : Z} {w : AlgebraicPrime}
    (m : Carries γ o.D p v) (k : Carries γ (z • o).D p w) : w = γ z • v := by
  apply detects_mark k
  intro u hu
  have e := carries_fixed m (o.mem_D_smul.mp hu)
  simpa [map_mul,mul_smul] using congrArg (γ z • ·) e

def GeometricMarks (α : Translations L Z) (γ : Z →ₜ* GalQ) (p : Nat.Primes)
    (f : {o : α.Place // o.IsOver p} → AlgebraicPrime) : Prop :=
  ∀ (o : α.Place) (h : o.IsOver p) (z : Z), f ⟨z • o,h.smul z⟩ = γ z • f ⟨o,h⟩

theorem forces_equivariant {f : {o : α.Place // o.IsOver p} → AlgebraicPrime}
    (k : GeometricMarks α γ p f) (h : o.IsOver p) (m : Carries γ o.D p v) :
    v = f ⟨o,h⟩ := by
  apply detects_mark m
  intro z hz
  rw [← k o h z]
  exact congrArg f (Subtype.ext (geometric_stabilizer.mp hz))

theorem geometric_marking (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (sur : Function.Surjective γ) (p : Nat.Primes) :
    ∃! f, GeometricMarks α γ p f := by
  choose f m using fun x : {o : α.Place // o.IsOver p} =>
    (geometric_returns A data sur x.2).exists
  refine ⟨f,fun o h z => marks_move (m ⟨o,h⟩) (m ⟨z • o,h.smul z⟩),?_⟩
  intro g k
  funext x
  exact (forces_equivariant k x.2 (m x)).symm

theorem geometric_comparison (A : Cone.Arithmetic α κ) (data : Setting E κ S γ)
    (sur : Function.Surjective γ) (p : Nat.Primes)
    {f : {o : α.Place // o.IsOver p} → AlgebraicPrime} (k : GeometricMarks α γ p f) :
    (∀ x : {o : α.Place // o.IsOver p}, Carries γ x.val.D p (f x)) ∧ (∀ v : AlgebraicPrime, v.p = p → ∃ x, f x = v) ∧
    (∀ (x : {o : α.Place // o.IsOver p}) (C : x.val.Completion) (j : ℕ), 0 < j →
      (atDegree (C.measure p) p j).map γ = ENNReal.ofReal (Real.log p) • sliceKernel j (f x)) := by
  have realizes (x : {o : α.Place // o.IsOver p}) : Carries γ x.val.D p (f x) := by
    obtain ⟨w,m,_⟩ := geometric_returns A data sur x.2
    rwa [← forces_equivariant k x.2 m]
  refine ⟨realizes,fun v e => ?_,fun x C j n =>
    completion_exact A data x.2 C n (realizes x)⟩
  obtain ⟨o,h⟩ := A.exists_place p
  obtain ⟨a,r⟩ := AlgebraicPrime.exists_smul_eq ((realizes ⟨o,h⟩).1.trans e.symm)
  obtain ⟨z,rfl⟩ := sur a
  exact ⟨_,(k o h z).trans r⟩

end ReturnComparison.Gaussian
