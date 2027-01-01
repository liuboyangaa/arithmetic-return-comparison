import Gaussian.HeightCriterion

/-! When Tied fixes the same projection, independently chosen
conjugates buy nothing. If exactness changes on any fibre, one
uniform positive obstruction works for all choices of operators. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}
variable {Z : Flow} {γ δ : Z →ₜ* GalQ} {c : GaussianFoundations.Curve L Z}
open GaussianFoundations.Integers (placesOver)

theorem tied_tests (h : Tied A c γ) (k : Tied B c γ) :
    SeparateTests M N ↔ SameReadings A B 1 := by
  rw [simultaneous_height]
  constructor
  · rintro ⟨d,e⟩
    rw [← aligned_identity e h k]
    exact aligned_readings e
  · exact fun e => ⟨1,aligned_iff.mpr e⟩

def UniformGap (A B : Zones L) : Prop :=
  ∃ (x : Qbar) (ε : ℝ), x ≠ 0 ∧ 0 < ε ∧ ∀ (M : Mx A) (N : Mx B) (a : GalQ) (m : ℕ),
    m * ε ≤ distortion M N (x^m) (a (x^m))

omit [Sheaves L] [Places L] in
theorem intrinsic_gap (M : Mx A) (N : Mx B) :
    UniformGap A B ↔ ¬ SeparateTests M N := by
  constructor
  · rintro ⟨x,ε,n,l,b⟩ e
    obtain ⟨a,h⟩ := e x n
    have j := b M N a 1
    simp only [pow_one,h,Nat.cast_one,one_mul] at j
    exact l.not_ge j
  intro e
  rw [simultaneous_height] at e
  obtain ⟨x,ε,n,l,b⟩ := single_gap e
  refine ⟨x,ε,n,l,fun M' N' a m => ?_⟩
  have q := pow_ne_zero m n
  have p := (map_ne_zero_iff a a.injective).mpr q
  rw [distortion_eq M' N' q p,← distortion_eq M N q p]
  exact b a m

theorem unstable_gap (M : Mx A) (N : Mx B) (h : Tied A c γ) (k : Tied B c δ)
    (p : Nat.Primes) (s : Stable γ c A p) (t : ¬ Stable δ c B p) :
    UniformGap A B := by
  rw [intrinsic_gap M N,simultaneous_height]
  rintro ⟨a,e⟩
  exact t ((aligned_stable e h k p).mp s)

end Scalars
end ReturnComparison.Gaussian
