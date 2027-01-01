import Gaussian.SignedWeil

/-! Use Function.invFun with unspecified values off the Weil subgroup,
as the raw interface allows. Continuity on inertia is proved by compactness. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms GaussianFoundations GaussianFoundations.Laurent Function Topology Set
open LocalLanglandsTheory NumberField QuaternionForms.Weil QuaternionForms.Weil.Numbers
open scoped Pointwise ComplexConjugate
namespace Realization
variable {p : Nat.Primes} {σ : GQ} {n : ℤ}
  {ι : Qb →ₐ[ℚ] PadicAlgCl p}
  {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

theorem res_inj (ι : Qb →ₐ[ℚ] PadicAlgCl p) : Injective (res ι) :=
  (restrict_injective ι).comp QuaternionForms.Local.gal_injective

def decode (ι : Qb →ₐ[ℚ] PadicAlgCl p) : GQ → WeilGroup p := Function.invFun (res ι)

theorem decode_res (w : WeilGroup p) : decode ι (res ι w) = w :=
  leftInverse_invFun (res_inj _) _

theorem decodes (h : Deg (place ι) p σ n) :
    WeilGroup.deg (decode ι σ) = n ∧ res ι (decode ι σ) = σ := by
  obtain ⟨w,l,rfl⟩ := signed_degree.mp h
  rw [decode_res]
  exact ⟨l,rfl⟩

theorem decode_mul {τ : GQ} {m : ℤ} (h : Deg (place ι) p σ n) (k : Deg (place ι) p τ m) :
    decode ι (σ * τ) = decode ι σ * decode ι τ := by
  obtain ⟨w,_,rfl⟩ := signed_degree.mp h
  obtain ⟨t,_,rfl⟩ := signed_degree.mp k
  rw [← map_mul,decode_res,decode_res,decode_res]

theorem finite_control (ι : Qb →ₐ[ℚ] PadicAlgCl p)
    {V : Set (WeilGroup p)} (v : V ∈ 𝓝 1) :
    ∃ A : Finset Qb, ∀ σ, Deg (place ι) p σ 0 → (∀ a ∈ A, σ a = a) → decode ι σ ∈ V := by
  obtain ⟨U,l,o,e⟩ := mem_nhds_iff.mp v
  let B (a : Qb) := {w : WeilGroup p | res ι w a ≠ a}
  have b (a) : IsOpen (B a) := by
    let O := ⋃ z : {z : Qb // z ≠ a}, {g : GQ | g a = z.val}
    have m : IsOpen O := isOpen_iUnion fun z => Motives.GalQ.isOpen_apply a z.val
    have r : B a = (res ι) ⁻¹' O := by
      ext w
      exact ⟨fun n => mem_iUnion.mpr ⟨⟨_,n⟩,rfl⟩,fun k => by
        obtain ⟨z,h⟩ := mem_iUnion.mp k
        exact fun y => z.property ((show res ι w a = z.val from h).symm.trans y)⟩
    rw [r]
    exact m.preimage (continuous_res ι)
  obtain ⟨A,c⟩ := ((isCompact_deg (p := p) 0).inter_right o.isClosed_compl).elim_finite_subcover B b (by
    intro x m
    by_contra n
    have one : x = 1 := res_inj ι (by
      rw [map_one]
      exact AlgEquiv.ext fun a => by_contra fun h => n (mem_iUnion.mpr ⟨a,h⟩))
    exact m.2 (one.symm ▸ e))
  refine ⟨A,fun τ h k => l (by_contra fun n => ?_)⟩
  obtain ⟨z,m⟩ := decodes h
  obtain ⟨a,u⟩ := mem_iUnion.mp (c (show decode ι τ ∈ _ from ⟨z,n⟩))
  obtain ⟨j,t⟩ := mem_iUnion.mp u
  exact t (by rw [m,k _ j])

end Realization
end ReturnComparison.Gaussian
