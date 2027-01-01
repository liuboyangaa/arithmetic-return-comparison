import Gaussian.FieldPeriods

/-! A geometric stabilizer already fixes every original-field test on
the evaluated row. No descent hypothesis on the larger algebra is used here. -/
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

open Transfer

theorem field_period_of_special (a : φ.PresentsCover N α)
    {z : Special L E'} {ψ : OpsIn E' (Fib u)} (h : z.IsPoint φ (rowPoint R u) ψ)
    {σ : Z} (t : ∀ b, z (α σ b) = z b) : FieldPeriod R u σ := by
  let i := φ.toSitedFieldEmbedding
  have range : i.range = N.field := a.toPresents.range_eq N.act.constants_le
  let j := ((N.act σ).comp (i.toPartialFieldEmb ⊤)
    fun _ _ X _ => range.le ⟨X,trivial,rfl⟩).total
  have k : z.IsPoint (.of (toOp L)) ((rowPoint R u).after i) ψ := by
    apply Special.IsPoint.of_entire
    intro b m
    change rowPoint R u (i (toOp L b).graph) = _
    rw [OpsIn.toFEmb_graph]
    exact h.hasValue (z.entire_le m)
  have r : z.IsPoint (.of (toOp L)) ((rowPoint R u).after j) ψ := by
    apply Special.IsPoint.of_entire
    intro b m
    change rowPoint R u (N.act σ (i (toOp L b).graph)) = (ψ (z b)).graph
    rw [OpsIn.toFEmb_graph,← a.act,← t b]
    exact h.hasValue (z.coe_entire_mem (α.ent σ (.mk b m)))
  intro ι f B m
  obtain ⟨X,-,rfl⟩ := range.ge m
  exact congrArg (fun x : GaussianFoundations.Galois.Point (lin L) (Fib u) => x X)
    (r.point_unique k toOp_surjective)

theorem field_period_of_geometric (a : φ.PresentsCover N α)
    (e : Evaluates φ R u o) {σ : Z} (m : σ ∈ o.D) : FieldPeriod R u σ := by
  obtain ⟨_,_,z,_,h⟩ := row_special a R u
  have k (b) : z.const (o.z b) = z b :=
    (Special.map_apply ..).symm.trans (congrArg (fun t : Special L _ => t b)
      ((evaluates_iff h).mp e))
  exact field_period_of_special a h fun b =>
    (k _).symm.trans ((congrArg z.const (m b)).trans (k b))

end ReturnComparison.Gaussian
