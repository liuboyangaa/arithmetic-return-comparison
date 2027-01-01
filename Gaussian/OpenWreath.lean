import GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import Gaussian.WreathFibre

/-! Descent of the Kummer input to an arbitrary open subgroup.
Use a single normal subgroup in the ambient group below both
open tests, then push the cocycle down. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace OpenGroups
open GeneralLinearForms.Unique GaussianFoundations Subgroup Function
open scoped Classical Topology

variable {Γ : Cpt} [TotallyDisconnectedSpace Γ] {H : Subgroup Γ}

theorem open_wreath (w : Wreath Γ) (o : IsOpen (H : Set Γ)) : Wreath H := by
  intro V B m _ b l p
  have t : IsOpen ((B.map H.subtype : Subgroup Γ) : Set Γ) :=
    o.isOpenMap_subtype_val _ b.2
  obtain ⟨L,n,k⟩ := GenericP.exists_on (Γ := Γ) (t.mem_nhds (B.map H.subtype).one_mem)
  have j : L.comap H.subtype ≤ V := by
    intro x u
    obtain ⟨y,i,e⟩ := k (show (x : Γ) ∈ L from u)
    exact l ((show y = x from Subtype.ext e) ▸ i)
  have := L.quotient_finite_of_isOpen n.2
  let := Fintype.ofFinite (Γ ⧸ L)
  obtain ⟨c,d,r,s⟩ := w L L m n n le_rfl p
  refine ⟨fun a => traceDown V (c (a : Γ)),
    (d.comp (traceDown V)).comp_continuous continuous_subtype_val,?_,?_⟩
  · intro σ τ x
    have e : c ((σ * τ : H) : Γ) =
        fun y => c (σ : Γ) y + c (τ : Γ) (((σ⁻¹ : H) : Γ) • y) := funext (r _ _)
    change traceDown V (c ((σ * τ : H) : Γ)) x = _
    rw [e]
    exact trace_rule _ _ σ⁻¹ x
  · intro f
    obtain ⟨v,rfl⟩ := trace_onto j f
    obtain ⟨a,i,e⟩ := s v
    obtain ⟨z,g,rfl⟩ := k i
    exact ⟨z,g,congrArg (traceDown V) e⟩

theorem open_generic (w : Wreath Γ) (o : IsOpen (H : Set Γ)) :
    Generic H :=
  s_generic (Γ.sub _ (Subgroup.isClosed_of_isOpen _ o)) (open_wreath w o)

open GaussianFoundations.Motives (GalQ)
theorem galois_generic (U : Subgroup GalQ) (o : IsOpen (U : Set GalQ)) :
    Generic U :=
  open_generic (Γ := { G := GalQ }) (s_kummer s_value) o

end OpenGroups

end ReturnComparison.Gaussian
