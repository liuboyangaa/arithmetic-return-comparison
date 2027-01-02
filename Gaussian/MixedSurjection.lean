import Gaussian.MixedHom
import Mathlib.Topology.Sequences

noncomputable section
namespace ReturnComparison.Gaussian
namespace MixedMoments
open Function Filter Set
open scoped Classical
variable {I P J A B Y : Type} [Group A] [Group B] [MetricSpace Y]
    {F : P → A → Prop} {G : P → B → Prop} {p : J → A → Y} {q : J → B → Y}
open Topology

omit [MetricSpace Y] in
theorem shifted (u : B →* B) (z : B → Y) (t : ∀ x, z (u x) = z x) (x : B)
    (n k : ℕ) :
    z (u^[k + n] x * (u^[k] x)⁻¹) = z (u^[n] x * x⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,iterate_succ_apply',iterate_succ_apply',← map_inv,← map_mul,t,ih]

theorem recur [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [FirstCountableTopology B] (v : ∀ j, Continuous (q j)) (d : Detects q)
    (u : B →* B) (c : Continuous u) (t : ∀ j x, q j (u x) = q j x) : Surjective u := by
  intro x
  let R (y : B) := fun j => q j y
  have l : Continuous R := continuous_pi v
  let z (n : ℕ) := u^[n] x
  obtain ⟨y,f,m,b⟩ := CompactSpace.tendsto_subseq z
  have h : Tendsto (fun i => R (z (f (i + 1)) * (z (f i))⁻¹)) atTop (𝓝 (R 1)) := by
    simpa only [comp_def,mul_inv_cancel] using
      (l.tendsto _).comp ((b.comp (tendsto_add_atTop_nat 1)).mul b.inv)
  let V (a : B) := R (u a * x⁻¹)
  have k : IsClosed (range V) :=
    (isCompact_range (l.comp (c.mul continuous_const) : Continuous V)).isClosed
  have e (i : ℕ) : R (z (f (i + 1)) * (z (f i))⁻¹) ∈ range V := by
    obtain ⟨n,g⟩ := Nat.exists_eq_add_of_lt (m (Nat.lt_succ_self i))
    refine ⟨z n,?_⟩
    funext j
    change q j (u (u^[n] x) * x⁻¹) = q j (u^[f (i + 1)] x * (u^[f i] x)⁻¹)
    rw [g,← iterate_succ_apply' u n x,← shifted u _ (t j) x (n+1) (f i)]
    simp only [Nat.add_assoc]
  obtain ⟨a,g⟩ := k.mem_of_tendsto h (Eventually.of_forall e)
  exact ⟨a,mul_inv_eq_one.mp (d _ fun j => congrFun g j)⟩

end MixedMoments
end ReturnComparison.Gaussian
