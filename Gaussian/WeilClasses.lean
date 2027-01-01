import Gaussian.WeilLabels

/-! Centered labels on the rational field alone imply conjugacy on
the compact factor. -/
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

theorem labels_to_classes [CompactSpace A]
    (h : D.Laws baseQ) (k : D'.Laws baseQ)
    (r : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (m : CenteredLabels T e) (z : D.Z) :
    IsConj (w (S.f z).2) (T.f (e z)).2 := by
  have l := of_laws h
  have u := of_laws k
  have q := S.of_keeps T l u r
  apply compact_classes
  intro ρ i
  obtain ⟨Y,b⟩ := k.aut _ _ (centered_rep T ρ)
  have c : D.Attached baseQ (centered T ρ ∘ S.lift T w) Y :=
    (q.same_attached l u).mp b
  have t := m ρ i Y b
  have p := h.unique _ _ _ _ c.2.1 t.2.1 (c.2.2.mono fun v a => by
    obtain ⟨x,d,f⟩ := a
    exact ⟨x,f,h.good _ _ _ t v x d⟩) z (base_mem D z)
  change (centered T ρ (S.lift T w z)).trace = (centered T ρ (e z)).trace at p
  rw [← centered_trace,← centered_trace,S.lifted] at p
  exact p

omit [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace B]
    [TopologicalSpace.MetrizableSpace B] in
theorem transport_keeps (r : CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ w)
    (l : ∀ z, W.gal (φ z) = D.gal z) (k : ∀ z, W.gal (φ' z) = D'.gal z)
    (t : ∀ z, φ' (S.lift T v z) = φ z)
    (b : ∀ x, IsConj (w x) (v x)) :
    CentralKernel.Preserves S.frobenius T.frobenius S.γ T.γ v := by
  constructor
  · intro x
    have n := congrArg W.gal (t (sec S x))
    rw [l,k,← S.gal,← T.gal, S.lifted,sec_val] at n
    exact n.symm
  · intro H _ _ _ _ ρ
    filter_upwards [r.2 H ρ] with p a x y u j i h
    obtain ⟨f,c⟩ := a x y _ j i rfl
    obtain ⟨g,d⟩ := isConj_iff.mp (b x)
    refine ⟨g*f,?_⟩
    rw [← h,← d,show g*f*y*(g*f)⁻¹ = g*(f*y*f⁻¹)*g⁻¹ by group,
      map_mul ρ,map_mul ρ,c,← map_mul,← map_mul]

end WeilDescent
end ReturnComparison.Gaussian
