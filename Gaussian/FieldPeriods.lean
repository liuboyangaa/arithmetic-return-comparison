import Gaussian.CopyPeriods

/-! Return times on the original field detect all periods on the realized
curve, outside one null set per prime. Compactness keeps a common witness. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set BoundedContinuousFunction
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Lin.Sub GaussianFoundations.Places
open GaussianFoundations.Motives.GaloisCurveConstruction
open scoped ENNReal

namespace Transfer
variable {Λ Ω : Lin} [World Λ] [World Ω] [Integers.Large Λ] [Sheaves Λ] [Places Λ] [Sheaves Ω] [Places Ω]
  {ι κ T : Type} [Finite ι] [Finite κ] {P : Set Site}
  (D : PrimeDivisors Λ Nat.Primes) (p : Nat.Primes)
  {Z : Flow} {Θ : Theta Λ} {N : Cover Θ Z} (R : Realisation N Ω) {S : Set Z}

def FieldPeriod (u : Ω.Place) (z : Z) : Prop :=
  ∀ (ι : Type) [Finite ι] (B : Λ.Sub ι), N.field B →
    val u (R.ext (N.act z B)) = val u (R.ext B)

theorem misses_le (s : IsCompact S) :
    placesOver (R.ext.weak.primes D) p {v | ¬∃ u ∈ S, u ∈ R.curve.stab v} ≤
    placesOver (R.ext.weak.primes D) p {v | ¬∃ u ∈ S, FieldPeriod R v u} := by
  let I := Σ' (ι : Type) (_ : Finite ι) (B : Ω.Sub ι), R.curve.Alg B
  let P (v : Ω.Place) : I → Set Z := fun ⟨_, _, B, _⟩ =>
    {u | val v (R.curve.tr u B) = val v B}
  have : Nonempty I := ⟨Unit, inferInstance, ⊤, by simp⟩
  have dir (i j : I) : ∃ k, ∀ v, P v k ⊆ P v i ∩ P v j := by
    obtain ⟨ι, _, B, b⟩ := i
    obtain ⟨κ, _, C, c⟩ := j
    refine ⟨⟨_, inferInstance, _, R.field.prod b c⟩, fun v u (h : _ = _) => ?_⟩
    rw [← dist_eq_zero, PHom.map_prod _ b c, Lax.map_prod, Lax.map_prod,
      dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg] at h
    exact h.imp dist_eq_zero.1 dist_eq_zero.1
  refine (measure_mono fun v h => ?_).trans
    (placesOver_iUnion_le (R.ext.weak.primes D) p
      (U := fun i => {v | ¬∃ u ∈ S, u ∈ P v i})
      (fun ⟨_, _, B, _⟩ => (isClosed_exists_val s (R.curve.continuous_tr B) B).isOpen_compl)
      (fun i j => (dir i j).imp fun k h =>
        ⟨fun v => mt (.imp fun _ => .imp_right fun m => (h v m).1),
         fun v => mt (.imp fun _ => .imp_right fun m => (h v m).2)⟩)
      fun ⟨ι, _, B, b⟩ => ?_)
  · by_contra n
    have c : ∀ i, IsClosed (P v i) := fun ⟨_, _, B, _⟩ =>
      isClosed_eq ((val v).continuous.comp (R.curve.continuous_tr B)) continuous_const
    obtain ⟨i, e⟩ := s.elim_directed_family_closed (P v) c (by
      rw [Set.disjoint_left]
      exact fun u m k => h ⟨u, m, fun ι _ B b => mem_iInter.1 k ⟨ι, ‹_›, B, b⟩⟩)
      fun i j => (dir i j).imp fun k h => subset_inter_iff.1 (h v)
    exact n (mem_iUnion.2 ⟨i, fun ⟨u, m, k⟩ => Set.disjoint_left.1 e m k⟩)
  · obtain ⟨Y,f,e⟩ := compact_copy D p R s b
    exact e.le.trans (measure_mono fun _ => mt (.imp fun _ => .imp_right fun h => h ι Y f))

theorem compact_hits (s : IsCompact S) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p,
      (∃ z ∈ S, FieldPeriod R v z) → ∃ z ∈ S, z ∈ R.curve.stab v := by
  have closed : IsClosed {x : Ω.Place × Z | FieldPeriod R x.1 x.2} := by
    simp only [FieldPeriod, ← dist_eq_zero (x := val _ _), ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun m => isClosed_eq
        (continuous_dist_val₂ continuous_fst (R.ext.continuous.comp
          (N.act.continuous m)).snd' continuous_const) continuous_const
  have meas : MeasurableSet {v | ¬∃ z ∈ S, FieldPeriod R v z} :=
    (isClosed_exists_mem (Γ := fun v => {z | FieldPeriod R v z}) s closed).measurableSet.compl
  have h := ae_eq_of_subset_of_measure_ge
    (fun _ => mt (.imp fun _ k => ⟨k.1,stab_val R k.2⟩))
    (misses_le D p R s) meas.nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [h] with v e k
  change (¬∃ z ∈ S, FieldPeriod R v z) = (¬∃ z ∈ S, z ∈ R.curve.stab v) at e
  exact by_contra fun l => (e.mpr l) k

open TopologicalSpace

theorem periods_ae :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∀ z : Z,
      FieldPeriod R v z ↔ z ∈ R.curve.stab v := by
  have almost (U : countableBasis Z) :
      ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, IsCompact (closure U.val) →
        (∃ z ∈ closure U.val, FieldPeriod R v z) →
          ∃ z ∈ closure U.val, z ∈ R.curve.stab v := by
    by_cases c : IsCompact (closure U.val)
    · exact (compact_hits D p R c).mono fun _ h _ => h
    exact .of_forall fun _ k => (c k).elim
  filter_upwards [ae_all_iff.mpr almost] with v h z
  refine ⟨fun b => by_contra fun n => ?_,fun m => stab_val R m⟩
  obtain ⟨K,c,k,s⟩ := exists_compact_subset (R.curve.isClosed_stab v).isOpen_compl n
  obtain ⟨U,m,l,d⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open k isOpen_interior
  have sub := closure_minimal (d.trans interior_subset) c.isClosed
  obtain ⟨w,f,g⟩ := h ⟨U,m⟩ (c.of_isClosed_subset isClosed_closure sub)
    ⟨z,subset_closure l,b⟩
  exact s (sub f) g

end Transfer

end ReturnComparison.Gaussian
