import Gaussian.CyclicClosure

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

omit [TotallyDisconnectedSpace Γ] in
theorem on_closed (k : Strong γ δ S) (C : Subgroup (G × H))
    (b : Inside C S) : Inside C.topologicalClosure S :=
  fun _ m => closure_minimal (t := {p : G × H | S p.1 p.2}) (fun p t => b p t) k.2.2.1.closed m

theorem piece (k : Strong γ δ S) (a : Aligned γ δ S Φ)
    (u : Upto S Φ Q (N G)) (x : G) :
    ∃ C : Subgroup (G × H), IsClosed (C : Set (G × H)) ∧ Φ ≤ C ∧
      C ≤ Q.topologicalClosure ∧ Inside C S ∧ ∃ y, (x,y) ∈ C := by
  obtain ⟨y,t⟩ := u.2.2.2.2.2.1 x
  obtain ⟨b,f,j⟩ := u.2.2.2.2.2.2 _ t
  let z : G × H := (b,1) * (x,y)
  let U := zpowers z ⊔ Φ
  have s : Φ ≤ U := le_sup_right
  have l : U ≤ Q := sup_le (zpowers_le.mpr (Q.mul_mem (u.2.2.2.2.1 b f) t)) u.2.2.2.1
  refine ⟨U.topologicalClosure,isClosed_closure,s.trans U.le_topologicalClosure,
    topologicalClosure_mono l,on_closed k U j.2,?_⟩
  obtain ⟨w,r⟩ := ex1 a.1 (small k f)
  have p : z ∈ U := mem_sup_left (mem_zpowers _)
  exact ⟨w⁻¹ * y,U.le_topologicalClosure (by
    simpa [z] using U.mul_mem (U.inv_mem (s r)) p)⟩

variable [(N G).Normal] [(N H).Normal]

theorem synchronized (k : Strong γ δ S) (a : Aligned γ δ S Φ)
    (u : Upto S Φ Q (N G)) :
    ∃ e : G ⧸ N G ≃ₜ* H ⧸ N H,
      ∀ p ∈ Q.topologicalClosure, e (QuotientGroup.mk p.1) = QuotientGroup.mk p.2 :=
  AdjointP.goursat Q.topologicalClosure isClosed_closure (N G) (N H)
    (IsoP.flat_closed _) (IsoP.flat_closed _)
    (fun x => (u.2.2.2.2.2.1 x).imp fun _ b => Q.le_topologicalClosure b)
    (covers_right k a u) (kernel_pair k a u)

end CyclicLift
end ReturnComparison.Gaussian
