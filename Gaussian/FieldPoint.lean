import Gaussian.CommonCharacters

/-! A periodic PPoint from the original Langlands definition restricts
to the presented field. Its entire period subgroup can be computed
from a specialization, without a measure on the set of PPoints. -/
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

variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

open LanglandsGroupTheory
open Maass.Legs (CoverPoint)
namespace Spectrum
variable {Δ : Lin} [Tensor Δ] {P : CoverPoint N Δ}

def pullPoint (P : CoverPoint N Δ) (i : GaussianFoundations.Galois.SitedFieldEmbedding (lin L) Λ)
    (r : i.range ≤ N.field) : GaussianFoundations.Galois.Point (lin L) Δ where
  toFun X := P (i X)
  map_top := by simp
  map_bot := by simp
  le_comap h := P.le_comap (r ⟨_,trivial,rfl⟩) (r ⟨_,trivial,rfl⟩) (i.le_comap h)
  rk_eq X := (P.rk_eq (r ⟨X,trivial,rfl⟩)).trans (i.rk_eq X)
  map_perm g X := by rw [i.map_perm,P.map_perm g (r ⟨X,trivial,rfl⟩)]

variable [Integers.Large Λ]

def chart (a : φ.PresentsCover N α) (P : CoverPoint N Δ) :=
  pullPoint P φ.toSitedFieldEmbedding (a.toPresents.range_eq N.act.constants_le).le

theorem chart_graph (a : φ.PresentsCover N α) (P : CoverPoint N Δ) (b : L) :
    chart a P (toOp L b).graph = P (φ b).graph := by
  change P (φ.toSitedFieldEmbedding (toOp L b).graph) = _
  rw [OpsIn.toFEmb_graph]

theorem chart_special (a : φ.PresentsCover N α) (P : CoverPoint N Δ) :
    ∃ (E : Type) (_ : CField E) (z : Special L E) (ψ : OpsIn E Δ),
      z.IsPoint (.of (toOp L)) (chart a P) ψ := by
  obtain ⟨E,_,z,ψ,h,_⟩ := Special.exists_of_point (.of (toOp L)) (chart a P) fun c m =>
    HasValue.exists_iff.2 (by
      change (chart a P (toOp L c).graph).comap _ = _
      rw [chart_graph,← P.map_comap _ (a.mem_consts.mp m)]
      simp)
  exact ⟨E,_,z,ψ,h⟩


theorem chart_periods (a : φ.PresentsCover N α) {z : Special L E'} {η : OpsIn E' Δ}
    (h : z.IsPoint (.of (toOp L)) (chart a P) η) :
    P.periods = α.periods z := by
  apply le_antisymm
  · intro σ m
    change ∀ b, z (α σ b) = z b
    have t : α.shift σ z = z := by
      apply Special.ext_entire
      intro b l
      apply SpecialPoints.injective η
      have n := h.hasValue (z.coe_entire_mem (α.ent σ (.mk b l)))
      have r := h.hasValue (z.entire_le l)
      rw [show (α.shift σ z) b = z (α σ b) from Special.comp_apply ..]
      apply n.unique
      have e := m _ _ (a.mem_range.mp ⟨b,rfl⟩)
      change chart a P (toOp L (α σ b)).graph = _
      rw [chart_graph, a.act, e, ← chart_graph a]
      exact r
    exact fun b => (show z (α σ b) = (α.shift σ z) b from (Special.comp_apply ..).symm).trans
      (congrArg (fun t : Special L E' => t b) t)
  intro σ t
  let i := φ.toSitedFieldEmbedding
  have range : i.range = N.field := a.toPresents.range_eq N.act.constants_le
  let j := ((N.act σ).comp (i.toPartialFieldEmb ⊤)
    fun _ _ X _ => range.le ⟨X,trivial,rfl⟩).total
  have jr : j.range ≤ N.field := by
    rintro _ _ _ ⟨X,_,rfl⟩
    exact N.act.mem σ (range.le ⟨X,trivial,rfl⟩)
  have r : z.IsPoint (.of (toOp L)) (pullPoint P j jr) η := by
    apply Special.IsPoint.of_entire
    intro b m
    change P (N.act σ (i (toOp L b).graph)) = (η (z b)).graph
    rw [OpsIn.toFEmb_graph,← a.act,← t b,← chart_graph a]
    exact h.hasValue (z.coe_entire_mem (α.ent σ (.mk b m)))
  intro ι f B m
  obtain ⟨X,-,rfl⟩ := range.ge m
  exact congrArg (fun x : GaussianFoundations.Galois.Point (lin L) Δ => x X)
    (r.point_unique h toOp_surjective)

end Spectrum

end ReturnComparison.Gaussian
