import Gaussian.WeilAmbiguity

/-! The Weil weight detects time in any compact splitting, without a
normalization of the chosen quotient. -/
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

def weight (h : W.IsWeil) : W.W →ₜ* Class ℚ :=
  (recip h baseQ).comp ⟨(MonoidHom.id W.W).codRestrict (W.sub baseQ)
    (fun y => over_rat W y baseQ),continuous_id.subtype_mk _⟩

theorem weight_onto (h : W.IsWeil) : Surjective (weight h) := by
  intro c
  obtain ⟨x,_,r⟩ := (h.abelian _ baseQ).onto c
  exact ⟨_,r⟩

omit [IsTopologicalGroup A] in
theorem weight_slope [CompactSpace A] (h : W.IsWeil) (q : Surjective φ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, pos (weight h (φ z)) = (S.f z).1.toAdd * c := by
  let g : Time →ₜ* D.Z := ⟨S.f.symm.toMonoidHom.comp (MonoidHom.inl _ _),
    S.f.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => pos (weight h (φ (g (.ofAdd t)))))
    (fun t u => by rw [show Multiplicative.ofAdd (t+u) = .ofAdd t * .ofAdd u from rfl,map_mul,map_mul,map_mul,Ideles.pos_mul])
  have cf : Continuous f := Ideles.continuous_pos.comp
    ((weight h).continuous.comp (φ.continuous.comp (g.continuous.comp continuous_id)))
  have E (z : D.Z) : pos (weight h (φ z)) = (S.f z).1.toAdd * f 1 := by
    have u : g (S.f z).1 * sec S (S.f z).2 = z := by
      apply S.f.injective
      rw [map_mul,sec_val,show g (S.f z).1 = S.f.symm ((S.f z).1,1) from rfl]
      simp
    conv_lhs => rw [← u,map_mul,map_mul,Ideles.pos_mul]
    have a : pos (weight h (φ (sec S (S.f z).2))) = 0 :=
      compact_weight h (φ.comp (sec S)) _
    rw [a,add_zero]
    change f (S.f z).1.toAdd = _
    simpa using map_real_smul f cf (S.f z).1.toAdd 1
  refine ⟨f 1,fun r => ?_,E⟩
  obtain ⟨y,l⟩ := weight_onto h (Ideles.real ℚ 1)
  obtain ⟨z,rfl⟩ := q y
  have b := E z
  rw [l,Ideles.pos_real,r,mul_zero] at b
  exact one_ne_zero b

end WeilDescent
end ReturnComparison.Gaussian
