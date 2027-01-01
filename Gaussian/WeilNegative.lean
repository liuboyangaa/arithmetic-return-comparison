import Gaussian.WeilLocalRule

/-! The local Weil rule is stated in nonnegative degree, while the
Satake tests use negative degree. Invert the full local element. -/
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

def Hit (F : Frames Z) (θ : Z →ₜ* W.W) (p : Nat.Primes) (j : K →+* Qb) (d : ℕ)
    (a : Class K) : Prop := ∃ g : WeilGroup p × S3, θ (F.adic p g) ∈ W.sub j ∧
    WeilGroup.deg g.1 = -(d : ℤ) ∧ W.artin j (θ (F.adic p g)) = a

def At (v : Pl K) (p : Nat.Primes) (d : ℕ) (a : Class K) : Prop :=
  ∃ y : (v.adicCompletion K)ˣ, a⁻¹ = GeneralLinearForms.MainStatements₂.Weil2.atPlace v y ∧ ‖y.val‖ = ((p.val : ℝ)^d)⁻¹

omit [IsTopologicalGroup Z] in
theorem hit_iff (h : W.IsWeil) (l : Linked F θ) (r : PlaceOf ((F.emb p).toRingHom.comp i) v) :
    Hit F θ p i d a ↔ At v p d a := by
  let f := θ.comp (F.adic p)
  rw [At,← (l.local_rule p).classes K i v d a⁻¹ r]
  constructor
  · rintro ⟨g,b,e,q⟩
    change f g ∈ W.sub i at b
    change W.artin i (f g) = a at q
    refine ⟨g⁻¹,?_,?_,?_⟩
    · change f g⁻¹ ∈ W.sub i
      rw [map_inv]
      exact inv_mem b
    · change -WeilGroup.deg g.1 = (d : ℤ)
      rw [e,neg_neg]
    · change W.artin i (f g⁻¹) = a⁻¹
      rw [map_inv,artin_inv h b,q]
  · rintro ⟨g',b,e,q⟩
    let g : WeilGroup p × S3 := g'
    change f g ∈ W.sub i at b
    change W.artin i (f g) = a⁻¹ at q
    refine ⟨g⁻¹,?_,?_,?_⟩
    · change f g⁻¹ ∈ W.sub i
      rw [map_inv]
      exact inv_mem b
    · exact congrArg Neg.neg e
    · change W.artin i (f g⁻¹) = a
      rw [map_inv,artin_inv h b,q,inv_inv]

end WeilDescent
end ReturnComparison.Gaussian
