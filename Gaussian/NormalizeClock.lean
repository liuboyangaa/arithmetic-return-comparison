import Gaussian.WeighSplit

/-! The clock weight is forced by the fixed Weil quotient at every
finite place. Only the underlying compact splitting is needed. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate PlaceOf atPlace)
open GeneralLinearForms.Unique (Cpt)
open LocalLanglandsTheory NumberField Filter Topology Function
open scoped Classical
open Parameters Realization
variable {W : Candidate} {D : LocalLanglandsTheory.Datum}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  {F : Frames Z} {θ : Z →ₜ* W.W} {p : Nat.Primes}
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (f : Z ≃ₜ* Time × A)


def revalue (c : ℝ) (m : c ≠ 0) : Time ≃ₜ* Time where
  toFun t := .ofAdd (t.toAdd * c)
  invFun t := .ofAdd (t.toAdd / c)
  left_inv t := congrArg Multiplicative.ofAdd (mul_div_cancel_right₀ t.toAdd m)
  right_inv t := congrArg Multiplicative.ofAdd (div_mul_cancel₀ t.toAdd m)
  map_mul' x y := congrArg Multiplicative.ofAdd (add_mul x.toAdd y.toAdd c)
  continuous_toFun := (continuous_id (X := ℝ)).mul continuous_const
  continuous_invFun := (continuous_id (X := ℝ)).div_const _

def reweight (c : ℝ) (m : c ≠ 0) : Z ≃ₜ* Time × A :=
  f.trans (ContinuousMulEquiv.mk'
    ((revalue c m).toHomeomorph.prodCongr (Homeomorph.refl A))
    (fun x y => Prod.ext (map_mul (revalue c m) x.1 y.1) rfl))

theorem local_time (h : W.IsWeil) (r : Linked F θ) (σ : GQ) (n : ℤ) (c : SU2)
    (l : Deg (F.datum.P p) p σ n) :
    pos (weight h (θ (F.datum.w p σ * F.datum.s p c))) = n * Real.log p := by
  let w := Realization.decode (F.emb p) σ
  have e : F.datum.w p σ * F.datum.s p c = F.adic p (w,Lie.S3.equivSU2.symm c) := by
    change F.adic p (w,1) * F.adic p (1,Lie.S3.equivSU2.symm c) = _
    rw [← map_mul];simp
  rw [e,finite_weight h r]
  exact congrArg (fun t : ℤ => (t : ℝ) * Real.log p) (decodes (ι := F.emb p) l).1

omit [IsTopologicalGroup A] in
theorem normalize_clock [CompactSpace A] (h : W.IsWeil) (r : Linked F θ) (q : Surjective θ) :
    ∃ S : Parameters.Clock F.datum A, (∀ z, (S.f z).1.toAdd = pos (weight h (θ z))) ∧
      (∀ z, (S.f z).2 = (f z).2) ∧ S.γ = F.π.comp (intoCompact f) := by
  obtain ⟨c,m,u⟩ := weigh_split f h q
  have j (z) : (reweight f c m z).1.toAdd = pos (weight h (θ z)) := (u z).symm
  exact ⟨⟨reweight f c m,fun _ _ _ _ a => (j _).trans (local_time h r _ _ _ a),
    F.π.comp (intoCompact f),split_gal f F.π⟩,j,fun _ => rfl,rfl⟩

end WeilDescent
end ReturnComparison.Gaussian
