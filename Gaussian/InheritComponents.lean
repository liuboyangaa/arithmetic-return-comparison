import Gaussian.ConnectedRelation

/-! Only one Galois kernel has to be checked once the two sets
of compact tests agree and both Frobenius families are dense. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

open GaussianFoundations.Motives (GalQ)
open OpenGroups

theorem related_projection (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    {x : A} {y : B} (r : Rel S.frobenius T.frobenius x y) :
    IsConj (S.γ x) (T.γ y) := by
  apply (s_char { G := GalQ }).2.2.1
  rintro _ ⟨n,ρ,rfl⟩
  have b := r _ _ ⟨n,ρ.comp S.γ,rfl⟩ ⟨n,ρ.comp T.γ,rfl⟩
    (automatic_galois S T h l _ ⟨n,ρ,rfl⟩) 1
  rw [pow_one,pow_one] at b
  exact b

theorem inherit_components (h : Correspondence D baseQ) (l : Correspondence D' baseQ)
    (a : GeneralLinearForms.Unique.Alike S.frobenius T.frobenius)
    (o : GeneralLinearForms.Unique.Over T.γ) :
    GeneralLinearForms.Unique.Over S.γ := by
  have c : (componentMapKernel S.γ : Set A) = connectedComponent 1 := by
    ext x
    constructor
    · intro k
      have m := (match_theory _ A B _ _ a).1
      obtain ⟨y,r⟩ := m.1.total x
      have j := related_projection S T h l r
      obtain ⟨g,p⟩ := isConj_iff.mp j
      have z : T.γ y = 1 := by rw [← p,show S.γ x = 1 from k];simp
      exact connected_rel m (classes_theory A B _ m) x y r
        (o.2.subset_connectedComponent (Subgroup.one_mem _) z)
    · intro k
      have e := S.γ.continuous.image_connectedComponent_subset 1 ⟨x,k,rfl⟩
      rw [connectedComponent_eq_singleton] at e
      exact (show S.γ x = S.γ 1 from e).trans (map_one S.γ)
  exact ⟨S.onto,by rw [c];exact isConnected_connectedComponent⟩

end WeilDescent
end ReturnComparison.Gaussian
