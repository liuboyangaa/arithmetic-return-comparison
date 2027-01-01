import Gaussian.WeilDetect
import GaussianModel.Foundations.Flow.Constructions
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.UnitaryRepresentations

/-! Only centered irreducible characters are required to read
conjugacy classes at time zero. -/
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
open FiniteCoverTheory.Completion (isConj_of_char)

theorem irr_separates {L : Flow} {x y : L} (a : L.pos x = L.pos y)
    (r : ∀ ρ : URep L, ρ.Irreducible → ρ.char x = ρ.char y) : IsConj x y := by
  refine isConj_of_char a (fun σ => ?_)
  have span {p} (m : p ∈ Submodule.span ℂ (Irr L)) : p (L.phase x) = p (L.phase y) :=
    m |> Submodule.span_induction (p := fun p _ => p (L.phase x) = p (L.phase y))
      (by rintro _ ⟨ρ,h,rfl⟩; simpa using r ρ h) rfl
      (by simp +contextual) (by simp +contextual)
  apply eq_of_forall_dist_le
  intro ε t
  obtain ⟨p,m,k⟩ := Irr.dense (f := fun u : L.ker => σ.char u)
    (σ.continuous_char.comp continuous_subtype_val) (fun u v => σ.char_comm u v) (half_pos t)
  have b := norm_sub_le_of_le (k (toKer L x)) (k (toKer L y))
  simpa [Zeros.coe_toKer,span m,dist_eq_norm] using b

variable [CompactSpace B] [TopologicalSpace.MetrizableSpace B]

theorem compact_classes {x y : B}
    (r : ∀ ρ : URep (Flow.prod B), ρ.Irreducible →
      ρ.char (Flow.inr B x) = ρ.char (Flow.inr B y)) : IsConj x y := by
  have j := irr_separates (by rw [Flow.pos_inr,Flow.pos_inr]) r
  obtain ⟨u,k⟩ := isConj_iff.mp j
  apply isConj_iff.mpr
  refine ⟨Flow.snd B u,?_⟩
  simpa only [map_mul,map_inv,Flow.snd_inr] using congrArg (Flow.snd B) k

end WeilDescent
end ReturnComparison.Gaussian
