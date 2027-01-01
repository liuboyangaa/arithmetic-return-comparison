import Gaussian.WeilShift

/-! Read the precise set of Artin values for a fixed branch and
all SU(2) arguments. -/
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

variable {f : ℕ} {c : SU2}

theorem hit_of_weil (h : W.IsWeil) (l : Linked F θ)
    (r : F.datum.Weil i v p x σ (-(m : ℤ))) (e : v.asIdeal.absNorm = p.val ^ f) (c : SU2) :
    Hit F θ p (shift F x i) (f*m) (W.artin i (θ (F.datum.loc p x σ c))) := by
  have k := move_degree.mp ((scaled_degree e).mp r.2.2)
  obtain ⟨w,d,b⟩ := signed_degree.mp k
  let g : WeilGroup p × S3 := (w,Lie.S3.equivSU2.symm c)
  have a : θ (F.datum.loc p x σ c) ∈ W.sub i :=
    (lies l _ _).mpr (loc_in_field r c)
  have t := conjugate_loc (g := g) b (Lie.S3.equivSU2.apply_symm_apply c)
  refine ⟨g,?_,d,?_⟩
  · rw [← t];exact (conjugate_fixes l).mp a
  · rw [← t];exact conjugate_class h l a

omit [IsTopologicalGroup Z] [NumberField K] in
theorem fixes_from_hit (l : Linked F θ) {g : WeilGroup p × S3}
    (b : θ (F.adic p g) ∈ W.sub (shift F x i)) :
    ∀ a, ((F.π x)⁻¹ * res (F.emb p) g.1 * F.π x) (i a) = i a := by
  intro y
  have m := sub_iff.mp b y
  rw [l.gal,F.sees] at m
  change res (F.emb p) g.1 (F.π x (i y)) = F.π x (i y) at m
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,m]
  exact (F.π x).symm_apply_apply _

end WeilDescent
end ReturnComparison.Gaussian
