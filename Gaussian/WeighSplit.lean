import Gaussian.LocalModulus

/-! Splitting a compact-by-line group without choosing the sign
or scale of the first factor. -/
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

def intoTime : Time →ₜ* Z :=
  ⟨f.symm.toMonoidHom.comp (MonoidHom.inl _ _),
    f.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

def intoCompact : A →ₜ* Z :=
  ⟨f.symm.toMonoidHom.comp (MonoidHom.inr _ _),
    f.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩

omit [IsTopologicalGroup Z] [IsTopologicalGroup A] in
theorem split_at (z : Z) : intoTime f (f z).1 * intoCompact f (f z).2 = z := by
  change f.symm ((f z).1,1) * f.symm (1,(f z).2) = z
  rw [← map_mul];simp

omit [IsTopologicalGroup Z] [IsTopologicalGroup A] in
theorem weigh_split [CompactSpace A] (h : W.IsWeil) (q : Surjective θ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, pos (weight h (θ z)) = (f z).1.toAdd * c := by
  let p := (weight h).comp (θ.comp (intoTime f))
  let a : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => pos (p (.ofAdd t))) fun t s =>
    by rw [show Multiplicative.ofAdd (t+s) = .ofAdd t * .ofAdd s from rfl,map_mul,Ideles.pos_mul]
  have b : Continuous a := continuous_pos.comp (p.continuous.comp continuous_id)
  have e (z : Z) : pos (weight h (θ z)) = (f z).1.toAdd * a 1 := by
    conv_lhs => rw [← split_at f z,map_mul,map_mul,Ideles.pos_mul]
    have v : pos (weight h (θ (intoCompact f (f z).2))) = 0 :=
      compact_weight h (θ.comp (intoCompact f)) _
    rw [v,add_zero]
    change a (f z).1.toAdd = _
    simpa using map_real_smul a b (f z).1.toAdd 1
  refine ⟨a 1,fun j => ?_,e⟩
  obtain ⟨y,d⟩ := weight_onto h (Ideles.real ℚ 1)
  obtain ⟨z,rfl⟩ := q y
  have w := e z
  rw [d,Ideles.pos_real,j,mul_zero] at w
  exact one_ne_zero w

omit [IsTopologicalGroup Z] [IsTopologicalGroup A] in
theorem split_gal (δ : Z →ₜ* GQ) (z : Z) :
    δ (intoCompact f (f z).2) = δ z := by
  have b : δ (intoTime f (f z).1) = 1 := by
    let p := δ.comp (intoTime f)
    have : PreconnectedSpace Time := inferInstanceAs (PreconnectedSpace ℝ)
    have u : p '' connectedComponent 1 ⊆ connectedComponent (p 1) :=
      p.continuous.image_connectedComponent_subset 1
    rw [connectedComponent_eq_singleton (p 1),map_one] at u
    have k : (f z).1 ∈ connectedComponent 1 :=
      isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ _)
    exact u ⟨_,k,rfl⟩
  conv_rhs => rw [← split_at f z,map_mul,b,one_mul]

end WeilDescent
end ReturnComparison.Gaussian
