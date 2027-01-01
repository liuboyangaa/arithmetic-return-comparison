import Gaussian.WeilIrreducibles

/-! Rational centered labels, using the source definitions of
irreducible time-trivial representations and of attachment. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open RamanujanSelberg (Pl)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Pointwise ComplexConjugate
open Parameters Realization
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
  {Z Y : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  {F : Frames Z} {G : Frames Y} {θ : Z →ₜ* W.W} {ψ : Y →ₜ* W.W}
  {p : Nat.Primes} {v : Pl K} {m d : ℕ} {x : Z} {σ : GQ} {a : Class K}
open GeneralLinearForms.Unique (Isogenous componentMapKernel Der)
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

variable {D D' : LocalLanglandsTheory.Datum}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {w v : A ≃ₜ* B} {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep Irr toKer)
variable [CompactSpace B] [TopologicalSpace.MetrizableSpace B]
  {e : D.Z ≃ₜ* D'.Z}

def centered (ρ : URep (Flow.prod B)) : D'.Z → LocalLanglandsTheory.Mat (Fintype.card ρ.ι) :=
  fun z => Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin ρ.ι)
    (ρ.hom (Flow.inr B (T.f z).2))

theorem centered_rep (ρ : URep (Flow.prod B)) : D'.IsRep baseQ (centered T ρ) := by
  constructor
  · simp [centered]
  · intro g u _ _
    simp [centered]
  · intro g _
    let i := Fintype.equivFin ρ.ι
    let z := Flow.inr B (T.f g).2
    have t : Matrix.conjTranspose (centered T ρ g) = Matrix.reindexAlgEquiv ℂ ℂ i (ρ.hom z⁻¹) := by
      rw [ρ.unitary]
      rfl
    rw [t]
    change _ * Matrix.reindexAlgEquiv ℂ ℂ i (ρ.hom z) = _
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  · exact (((ρ.continuous.comp ((Flow.inr B).continuous.comp T.f.continuous.snd)).matrix_reindex
      (Fintype.equivFin ρ.ι) (Fintype.equivFin ρ.ι))).continuousOn

theorem centered_trace (ρ : URep (Flow.prod B)) (z : D'.Z) :
    ρ.char (Flow.inr B (T.f z).2) = (centered T ρ z).trace :=
  ((Fintype.equivFin ρ.ι).symm.sum_comp _).symm

def CenteredLabels (e : D.Z ≃ₜ* D'.Z) : Prop :=
  ∀ ρ : URep (Flow.prod B), ρ.Irreducible →
    ∀ Y : RamanujanSelberg.RealIsobaricSum ℚ, D'.Attached baseQ (centered T ρ) Y →
      D.Attached baseQ (centered T ρ ∘ e) Y

end WeilDescent
end ReturnComparison.Gaussian
