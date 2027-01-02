import Gaussian.QuotientDiagrams

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Subgroup
open GeneralLinearForms.Unique.FullP GeneralLinearForms.Unique.CosetP
open GeneralLinearForms.Unique.CharacterStabilisers
open OpenGroups
open scoped Classical
variable {I : Type} {G H Γ : Cpt} [TotallyDisconnectedSpace Γ]
    {γ : G →ₜ* Γ} {δ : H →ₜ* Γ} {S : G → H → Prop}
    {Φ Q : Subgroup (G × H)} {F : I → G → Prop} {F' : I → H → Prop}

abbrev N (G : Cpt) := CentralIsogenyKernel G

theorem small (k : Strong γ δ S) : N G ≤ componentMapKernel γ :=
  fun _ t => (CyclicP.identityComponent_eq_ker k.1).le t.1.1.1

omit [TotallyDisconnectedSpace Γ] in
theorem closure_pair (k : Strong γ δ S)
    (u : Upto S Φ Q (N G)) {p : G × H} (m : p ∈ Q.topologicalClosure) :
    ∃ b ∈ N G, S (b * p.1) p.2 := by
  let V := {z : G × G × H | z.1 ∈ N G ∧ S (z.1 * z.2.1) z.2.2}
  have c : IsClosed V := (u.2.1.preimage continuous_fst).inter
    (k.2.2.1.closed.preimage (f := fun z : G × G × H => (z.1 * z.2.1,z.2.2)) (by fun_prop))
  have r : (Q : Set (G × H)) ⊆ Prod.snd '' V := by
    intro x h
    obtain ⟨a,f,j⟩ := u.2.2.2.2.2.2 x h
    exact ⟨(a,x),⟨f,by simpa using j.2 _ (mem_sup_left (mem_zpowers _))⟩,rfl⟩
  obtain ⟨⟨b,q⟩,⟨e,l⟩,rfl⟩ := closure_minimal r (continuous_snd.isClosedMap _ c) m
  exact ⟨b,e,l⟩

theorem zero_fiber (k : Strong γ δ S) (a : Aligned γ δ S Φ)
    (u : Upto S Φ Q (N G)) {y : H} (m : ((1:G),y) ∈ Q.topologicalClosure) :
    y ∈ N H := by
  obtain ⟨b,c,d⟩ := closure_pair k u m
  have r : S b y := by simpa using d
  obtain ⟨w,hw⟩ := ex1 a.1 (small k c)
  have t : w ∈ N H := ((s_iso G H Γ γ δ S k Φ a).1 _ hw).mp c
  obtain ⟨z,_,e⟩ := (s_full s_char G H Γ γ δ S k).2.1 _ _ _ (a.1.1 _ hw) r
  have := CentreP.normal_flat H
  exact e.symm ▸ Subgroup.Normal.conj_mem this w t z

end CyclicLift
end ReturnComparison.Gaussian
