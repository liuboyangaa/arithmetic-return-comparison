import Covers
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A quantitative refinement. On a common scalar fibre each finite
conjugacy class is detected by one permutation trace up to a positive
constant. The class is taken inside the image of the finite observation. -/

set_option autoImplicit false
namespace ReturnComparison
open Set MeasureTheory
noncomputable section
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : Set G}
  {t : Level G} (m : Clock t X Y) {x y : G}

def fixedCount (V : Subgroup G) (x : G) : ℝ :=
  Nat.card {z : G ⧸ V // x • z = z}

def classAt (t : Level G) (x : G) : Set G := {y | ∃ a : G, t.q x = t.q (a*y*a⁻¹)}

theorem same_probe_action (hx : t.q x = t.q y) (hc : m.c x = m.c y)
    (u : G) (z : G ⧸ m.probe u) : x • z = y • z := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
  change (↑(x*a) : G ⧸ m.probe u) = ↑(y*a)
  apply QuotientGroup.eq.mpr
  apply Subgroup.mem_comap.mpr
  have h : (t.q.prod m.c) x = (t.q.prod m.c) y := Prod.ext hx hc
  rw [map_mul, map_inv, map_mul, map_mul, h, inv_mul_cancel]
  exact Subgroup.one_mem _

theorem probe_count_eq (hy : y ∈ classAt t x) (hc : m.c x = m.c y) :
    fixedCount (m.probe x) y = fixedCount (m.probe x) x := by
  obtain ⟨a,ha⟩ := hy
  have e := same_probe_action m ha (by simp [hc, mul_comm]) x
  unfold fixedCount
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (MulAction.toPerm a)
  intro z
  change y • z = z ↔ x • (a • z) = a • z
  rw [e, mul_smul, mul_smul, inv_smul_smul]
  exact ⟨fun h => by rw [h], smul_left_cancel a⟩

theorem probe_count_zero (hx : m.c x = m.b) (hy : m.c y = m.b)
    (ne : y ∉ classAt t x) : fixedCount (m.probe x) y = 0 := by
  have empty : IsEmpty {z : G ⧸ m.probe x // y • z = z} := by
    refine ⟨fun z => ne ?_⟩
    let n : Clock t {x} {y} :=
      { m with onX := by simpa using hx, onY := by simpa using hy }
    have hit : Hits {y} (n.probe x) :=
      (hits_iff_fixed _ _).mpr ⟨y,rfl,z.val,z.property⟩
    obtain ⟨u, hu, a, e⟩ := n.detect (x := x) rfl hit
    exact ⟨a, by simpa [show u = y from hu] using e⟩
  simp [fixedCount]

theorem probe_formula (hx : m.c x = m.b) (hy : m.c y = m.b) :
    fixedCount (m.probe x) y =
      fixedCount (m.probe x) x * (classAt t x).indicator (fun _ => (1:ℝ)) y := by
  by_cases h : y ∈ classAt t x
  · rw [indicator_of_mem h, probe_count_eq m h (hx.trans hy.symm), mul_one]
  · rw [indicator_of_notMem h, mul_zero, probe_count_zero m hx hy h]

theorem class_mass [CompactSpace G] [IsTopologicalGroup G]
    {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} {u : U → G} {v : V → G}
    (hx : m.c x = m.b)
    (a : ∀ᵐ z ∂μ, m.c (u z) = m.b) (b : ∀ᵐ z ∂ν, m.c (v z) = m.b)
    (eq : ∀ H : Subgroup G, IsOpen (H : Set G) →
      (∫ z, fixedCount H (u z) ∂μ) = ∫ z, fixedCount H (v z) ∂ν) :
    (∫ z, (classAt t x).indicator (fun _ => (1:ℝ)) (u z) ∂μ) =
    (∫ z, (classAt t x).indicator (fun _ => (1:ℝ)) (v z) ∂ν) := by
  let H := m.probe x
  have op : IsOpen (H : Set G) := m.probe_open _
  let := H.quotient_finite_of_isOpen op
  have hit : Hits {x} H := ⟨x,rfl,1,by
    rw [one_mul, inv_one, mul_one]
    exact Subgroup.mem_zpowers _⟩
  obtain ⟨g, rfl, z, hz⟩ := (hits_iff_fixed _ _).mp hit
  have pos : 0 < fixedCount H g := by
    have : Nonempty {z : G ⧸ H // g • z = z} := ⟨⟨z,hz⟩⟩
    unfold fixedCount
    exact_mod_cast (Nat.card_pos (α := {z : G ⧸ H // g • z = z}))
  apply mul_left_cancel₀ pos.ne'
  rw [← integral_const_mul, ← integral_const_mul]
  exact (integral_congr_ae (a.mono fun _ h => (probe_formula m hx h).symm)).trans
    ((eq H op).trans (integral_congr_ae (b.mono fun _ h => probe_formula m hx h)))

end
end ReturnComparison
