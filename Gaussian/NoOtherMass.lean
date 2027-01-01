import Gaussian.Readings

/-! No invisible extra support. If all rational fibre orders vanish
at a place, so does the order of any nonnegative simple test. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places
open GaussianFoundations.Motives (ordAt HasOrder ae_ordAt ordAt_add ordAt_inf eq_of_ae_place continuous_ordAt)
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}
variable [Sheaves L] [Places L] {w : L.Place} {u v : AlgebraicPrime}
variable {M : Mx A} {N : Mx B} {a : GalQ}
open GaussianFoundations.Integers (placesOver)
open GaussianFoundations.Motives (ae_hasOrder ae_liesOver)

theorem simple_plus {φ ψ : AlgebraicPrime → ℝ}
    (s : AlgebraicPrime.Simple φ) (t : AlgebraicPrime.Simple ψ) :
    AlgebraicPrime.Simple (φ + ψ) := by
  obtain ⟨S,h⟩ := s.supp
  obtain ⟨T,k⟩ := t.supp
  refine ⟨s.loc.map₂ t.loc (· + ·),S ∪ T,fun u n => ?_⟩
  rw [Finset.notMem_union] at n
  simp [h u n.1,k u n.2]

theorem null_majorant (h : ∀ r, HasOrder w (A.D.div r) 0)
    {b : ℝ} (l : 0 ≤ b) (S : Finset ℕ) :
    ∃ ψ : AlgebraicPrime → ℝ, AlgebraicPrime.Simple ψ ∧ 0 ≤ ψ ∧
      HasOrder w (A.div ψ) 0 ∧ ∀ u : AlgebraicPrime, u.p ∈ S → b ≤ ψ u := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,⟨AlgebraicPrime.locConst_const 0,∅,fun _ _ => rfl⟩,le_rfl,?_,by simp⟩
    rw [A.div_zero]
    exact .zero w
  | @insert p T _ ih =>
    obtain ⟨φ,s,k,r,m⟩ := ih
    by_cases j : p = 0 ∨ p.Prime
    · have t := simple_over p
      have t' : AlgebraicPrime.Simple (b • oneOver p) :=
        ⟨t.loc.map (b * ·),{p},fun u n => by
          simp [oneOver,show u.p ≠ p by simpa using n]⟩
      have c : 0 ≤ b • oneOver p :=
        smul_nonneg l (oneOn_univ p ▸ oneOn_nonneg p Set.univ)
      have f : HasOrder w (A.div (oneOver p)) 0 := by
        have d := h (rationalPrimeOfIndex p)
        change HasOrder w (A.div (oneOver (natOf (rationalPrimeOfIndex p)))) 0 at d
        rwa [natOf_rpOf_of_prime j] at d
      refine ⟨_,simple_plus t' s,add_nonneg c k,?_,fun u e => ?_⟩
      · rw [A.div_add t' s,A.div_smul b t]
        simpa using (f.smul l).add r
      · rcases Finset.mem_insert.mp e with q | q
        · exact le_add_of_le_of_nonneg (by simp [oneOver,q]) (k _)
        · exact le_add_of_nonneg_of_le (c _) (m u q)
    exact ⟨_,s,k,r,fun u e =>
      m u ((Finset.mem_insert.mp e).resolve_left (fun q => j (q ▸ u.zero_or_prime)))⟩

theorem no_other_mass (h : ∀ r, HasOrder w (A.D.div r) 0)
    {φ : AlgebraicPrime → ℝ} (s : AlgebraicPrime.Simple φ)
    {t : ℝ} (m : HasOrder w (A.div φ) t) : t = 0 := by
  obtain ⟨S,k⟩ := s.supp
  obtain ⟨b,l⟩ := (s.loc.finite_image S).bddAbove
  obtain ⟨ψ,u,n,a,c⟩ := null_majorant h (le_max_left 0 b) S
  apply le_antisymm _ m.nonneg
  apply m.le a (A.div_mono s u ?_)
  intro v
  by_cases e : v.p ∈ S
  · exact le_trans (l ⟨v,e,rfl⟩) ((le_max_right _ _).trans (c v e))
  rw [k v e]
  exact n v

end Scalars
end ReturnComparison.Gaussian
