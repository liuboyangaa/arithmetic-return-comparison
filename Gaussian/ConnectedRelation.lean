import Gaussian.InheritFiniteness

/-! Connectedness of the Galois kernel transfers through the
closed matching of conjugacy classes. No comparison homomorphism is
used to verify connectedness. -/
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

variable {R : A → B → Prop}

theorem closed_rel (c : Classes R) {V : Set A} (v : IsClosed V) :
    IsClosed {y | ∃ x, R x y ∧ x ∈ V} := by
  have w := isClosedMap_snd_of_compactSpace _ (c.closed.inter (v.preimage continuous_fst))
  convert w using 1
  ext y
  exact ⟨fun ⟨x,h⟩ => ⟨(x,y),h,rfl⟩,by rintro ⟨⟨x,y⟩,h,rfl⟩;exact ⟨x,h⟩⟩

theorem clopen_rel (m : Match R) (c : Classes R) {V : Set A} (v : IsClopen V) :
    IsClopen {y | ∀ x, R x y → x ∈ V} := by
  constructor
  swap
  · rw [← isClosed_compl_iff]
    convert closed_rel c v.2.isClosed_compl using 1
    ext y
    simp
  · let U := {x | ∀ z : A, z*x*z⁻¹ ∈ V}
    have d : IsClosed U := by
      rw [show U = ⋂ z : A, (fun x => z*x*z⁻¹) ⁻¹' V from by ext; simp [U]]
      exact isClosed_iInter fun z => v.1.preimage (by fun_prop)
    convert closed_rel c d using 1
    ext y
    constructor
    · intro h
      obtain ⟨x,u⟩ := m.2.total y
      exact ⟨x,u,fun z => h _ (m.1.conj _ _ z u)⟩
    · rintro ⟨x,r,f⟩ t a
      obtain ⟨g,l⟩ := isConj_iff.mp ((c.classes _ _ _ _ r a).mpr (IsConj.refl _))
      rw [← l]
      exact f g

theorem connected_rel (m : Match R) (c : Classes R) (x : A) (y : B)
    (p : R x y) (b : y ∈ connectedComponent (1 : B)) :
    x ∈ connectedComponent (1 : A) := by
  rw [connectedComponent_eq_iInter_isClopen,Set.mem_iInter]
  rintro ⟨V,v,h⟩
  refine (clopen_rel m c v).connectedComponent_subset (x := (1 : B)) ?_ b x p
  intro z r
  have q := (OpenGroups.pair_theory A B R m).1.2.2.2.2 z 1 r
  rw [Subgroup.mem_bot,Subgroup.mem_bot] at q
  rw [q.mpr rfl]
  exact h

end WeilDescent
end ReturnComparison.Gaussian
