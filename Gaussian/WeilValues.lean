import Gaussian.WeilHit

/-! A local class occurring at one position can be realized in
the other frame without matching local maps. -/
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

variable {f : ℕ}
theorem weil_of_hit (h : W.IsWeil) (l : Linked F θ)
    (b : Hit F θ p (shift F x i) (f*m) a) (e : v.asIdeal.absNorm = p.val ^ f)
    (t : ∀ y : 𝓞 K, y ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom i y ∈ F.datum.prime p x) :
    ∃ σ c, F.datum.Weil i v p x σ (-(m : ℤ)) ∧
      W.artin i (θ (F.datum.loc p x σ c)) = a := by
  obtain ⟨g,r,d,y⟩ := b
  let σ := (F.π x)⁻¹ * res (F.emb p) g.1 * F.π x
  have z : res (F.emb p) g.1 = F.π x * σ * (F.π x)⁻¹ := by unfold σ;group
  have q : Deg (F.datum.prime p x) v.asIdeal.absNorm σ (-(m : ℤ)) :=
    (scaled_degree e).mpr (move_degree.mpr (signed_degree.mpr ⟨g.1,d,z⟩))
  have w : F.datum.Weil i v p x σ (-(m : ℤ)) := ⟨t,fixes_from_hit l r,q⟩
  refine ⟨σ,Lie.S3.equivSU2 g.2,w,?_⟩
  have b := (lies l _ _).mpr (loc_in_field w (Lie.S3.equivSU2 g.2))
  rw [← conjugate_class (x := x) h l b]
  exact (congrArg (fun y => W.artin (shift F x i) (θ y))
    (conjugate_loc (g := g) z rfl)).trans y

theorem same_values (h : W.IsWeil) (l : Linked F θ) (k : Linked G ψ)
    (s : Test i) :
    ∃ σ c, G.datum.Weil i s.v s.p (s.choice G.datum) σ (-(s.m : ℤ)) ∧
      W.artin i (ψ (G.datum.loc s.p (s.choice G.datum) σ c)) =
      W.artin i (θ (s.value F.datum).val) := by
  obtain ⟨f,_,_,e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.mp s.above)
  have r := (hit_iff h l (shift_place (s.weil F.datum))).mp
    (hit_of_weil h l (s.weil F.datum) e s.c)
  exact weil_of_hit h k ((hit_iff h k (shift_place (s.weil G.datum))).mpr r) e
    (s.weil G.datum).1

end WeilDescent
end ReturnComparison.Gaussian
