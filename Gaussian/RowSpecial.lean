import Gaussian.MeasuredLimit

/-! Specialization of a row of an arbitrary realization, by evaluating
the original operator graphs. No choice of a return label is used. -/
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

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

def rowPoint (R : Realisation N Ω) (u : Ω.Place) :
    GaussianFoundations.Galois.Point Λ (Fib u) :=
  (⟨val u,val_perm u⟩ : GaussianFoundations.Galois.Point Ω (Fib u)).after R.ext.toFieldEmbedding

omit [Integers.Large Λ] in
theorem row_special (a : φ.PresentsCover N α) (R : Realisation N Ω) (u : Ω.Place) :
    ∃ (E : Type) (_ : CField E) (z : Special L E) (ψ : OpsIn E (Fib u)),
      z.IsPoint φ (rowPoint R u) ψ := by
  obtain ⟨E,_,z,ψ,h,_⟩ := Special.exists_of_point φ (rowPoint R u) fun c m =>
    HasValue.exists_iff.2 (by
      change (val u (R.ext (φ c).graph)).comap _ = _
      rw [← val_comap u _ (R.ext.neutral_iff.mpr (a.mem_consts.mp m))]
      rw [← GaussianFoundations.Hom.map_comap]
      simp)
  exact ⟨E,_,z,ψ,h⟩

theorem row_graph (a : φ.PresentsCover N α) {σ : Z}
    (m : σ ∈ R.curve.stab u) (b : L) :
    rowPoint R u (φ (α σ b)).graph = rowPoint R u (φ b).graph := by
  rw [a.act]
  exact stab_val R m _ _ (a.mem_range.mp ⟨b,rfl⟩)

theorem row_periods (a : φ.PresentsCover N α)
    {z : Special L E'} {ψ : OpsIn E' (Fib u)} (h : z.IsPoint φ (rowPoint R u) ψ) :
    R.curve.stab u ≤ α.periods z := by
  intro σ m
  change ∀ b, z (α σ b) = z b
  have t : α.shift σ z = z := by
    apply Special.ext_entire
    intro b l
    apply SpecialPoints.injective ψ
    have n := h.hasValue (z.coe_entire_mem (α.ent σ (.mk b l)))
    have r := h.hasValue (z.entire_le l)
    rw [show (α.shift σ z) b = z (α σ b) from Special.comp_apply ..]
    exact n.unique (show HasValue (rowPoint R u).toSpec (φ (α σ b)) _ from
      (row_graph a m b).trans r)
  exact fun b => (show z (α σ b) = (α.shift σ z) b from (Special.comp_apply ..).symm).trans
    (congrArg (fun t : Special L E' => t b) t)

def Evaluates (φ : OpsIn L Λ) (R : Realisation N Ω) (u : Ω.Place) (o : α.Place) : Prop :=
  ∀ b ∈ entire L, rowPoint R u (φ b).graph =
    rowPoint R u (φ (o.z b : L)).graph

omit [Integers.Large Λ] in
theorem evaluates_iff {z : Special L E'} {ψ : OpsIn E' (Fib u)}
    (h : z.IsPoint φ (rowPoint R u) ψ) :
    Evaluates φ R u o ↔ o.z.map z.const = z := by
  have k (b) : HasValue (rowPoint R u).toSpec (φ (o.z b : L))
      (ψ ((o.z.map z.const) b)) := by
    rw [Special.map_apply,z.const_apply]
    exact h.hasValue (z.finite.const_mem (o.z b).mem)
  constructor
  · intro e
    apply Special.ext_entire
    intro b m
    apply SpecialPoints.injective ψ
    exact (k b).unique ((e b m).symm.trans (h.hasValue (z.entire_le m)))
  · intro e b m
    have l := k b
    rw [e] at l
    exact (h.hasValue (z.entire_le m) : _ = _).trans (Eq.symm l)

theorem evaluates_periods (a : φ.PresentsCover N α) (e : Evaluates φ R u o) :
    R.curve.stab u ≤ o.D := by
  obtain ⟨_,_,z,_,h⟩ := row_special a R u
  have k (b) : z.const (o.z b) = z b :=
    (Special.map_apply ..).symm.trans (congrArg (fun t : Special L _ => t b)
      ((evaluates_iff h).mp e))
  intro σ m b
  exact z.const.injective ((k _).trans ((row_periods a h m b).trans (k b).symm))

theorem periodic_evaluation (a : φ.PresentsCover N α) (R : Realisation N Ω)
    {u : Ω.Place} (m : R.curve.stab u ≠ ⊥) : ∃! o : α.Place, Evaluates φ R u o := by
  have := a.algClosed N.act.constants_le
  obtain ⟨_,_,_,_,_,G⟩ := a.globalCurve
  obtain ⟨_,_,z,_,h⟩ := row_special a R u
  have l : α.periods z ≠ ⊥ := fun t => m (le_bot_iff.mp ((row_periods a h).trans t.le))
  obtain ⟨o,e⟩ := G.some.exists_place l
  refine ⟨o,(evaluates_iff h).mpr e,fun y t => Place.ext fun b => z.const.injective ?_⟩
  rw [← Special.map_apply,← Special.map_apply,(evaluates_iff h).mp t,e]

end ReturnComparison.Gaussian
