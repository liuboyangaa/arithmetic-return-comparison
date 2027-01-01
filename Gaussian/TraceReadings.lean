import Gaussian.DegreeOne

/-! The trace at just one Frobenius above each remaining degree-one
prime is a complete invariant of the character. The dimension, the
other eigenvalue moments, and all higher-degree primes are withheld. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Integers
open LanglandsGroupTheory Filter Topology Set
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)

namespace Spectrum
variable {L : Lin} [World L] [Integers.Large L] {Θ : Theta L}
  {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  (Λ : Labels N E) {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  {X : Type} [TopologicalSpace X] [T2Space X]

abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
variable {n m : ℕ} {ρ : Λ.group →ₜ* U n} {σ : Λ.group →ₜ* U m}
  {a b : Place E → ℂ}

def tr {n : ℕ} (x : U n) : ℂ := x.val.trace

theorem unitary_compact (n : ℕ) : CompactSpace (U n) := isCompact_iff_compactSpace.mp <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
    fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

attribute [local instance] unitary_compact

theorem tr_continuous : Continuous (tr (n := n)) := continuous_subtype_val.matrix_trace

variable {Λ}
def Reads (ρ : Λ.group →ₜ* U n) (a : Place E → ℂ) : Prop :=
  ∀ᶠ v in cofinite, primeDegree v = 1 → ∃ u, Λ.IsFrob v u ∧ tr (ρ u) = a v

theorem Reads.all (h : Reads ρ a) :
    ∀ᶠ v in cofinite, primeDegree v = 1 → ∀ u, Λ.IsFrob v u → tr (ρ u) = a v := by
  filter_upwards [h,Λ.eventually_conj ρ Motives.Local.noSmall_unitary] with v k l d u f
  obtain ⟨y,w,e⟩ := k d
  obtain ⟨g,t⟩ := l y u w f
  rw [t, ← e, tr, tr, map_mul, Submonoid.coe_mul, Matrix.trace_mul_comm,
    ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]

theorem Reads.iff {a b : Place E → ℂ} (h : Reads ρ a) (k : Reads σ b) :
    (∀ᶠ v in cofinite, primeDegree v = 1 → a v = b v) ↔
      ∀ z, tr (ρ z) = tr (σ z) := by
  constructor
  · intro e
    apply degree_one_ext Λ ρ σ tr_continuous tr_continuous
    filter_upwards [h.all,k.all,e] with v f g t d z u
    exact (f d z u).trans ((t d).trans (g d z u).symm)
  · intro e
    filter_upwards [h,k.all] with v f g d
    obtain ⟨u,m,l⟩ := f d
    exact l.symm.trans ((e u).trans (g d u m))

theorem Reads.unique (h : Reads ρ a) (k : Reads σ a) : ∀ z, tr (ρ z) = tr (σ z) :=
  (h.iff k).mp (.of_forall fun _ _ => rfl)

theorem Reads.dimension (h : Reads ρ a) (k : Reads σ a) : n = m := by
  simpa [tr] using h.unique k 1

theorem reads_of_spectrum {α : Place E → Multiset ℂ}
    (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = α v) :
    Reads ρ fun v => (α v).sum := by
  filter_upwards [Λ.eventually_exists,h] with v ⟨u,k⟩ m _
  exact ⟨u,k,by rw [tr, Matrix.trace_eq_sum_roots_charpoly,m u k]⟩

end Spectrum

end ReturnComparison.Gaussian
