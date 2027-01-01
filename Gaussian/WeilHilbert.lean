import Gaussian.HilbertStep

/-! The compact Hilbert property follows from the original Weil
quotient axioms and the connectedness of the Galois kernel. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal componentMapKernel)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ Qbar)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function Topology Subgroup
open Parameters Realization OpenGroups
open scoped Classical
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D : LocalLanglandsTheory.Datum} {A : Cpt}
    (S : Parameters.Clock D A) {φ : D.Z →ₜ* W.W}

open IntermediateField

theorem weil_hilbert (h : W.IsWeil) (o : GeneralLinearForms.Unique.Over S.γ)
    (t : ∀ z, W.gal (φ z) = D.gal z) (q : Surjective φ) (p : IsProperMap φ)
    (k : KilledBelow D φ) : Hilbert A := by
  intro V g r η v n b u m d
  let U := V.map S.γ.toMonoidHom
  obtain ⟨l,e⟩ := open_image o V v
  obtain ⟨a,f⟩ := open_fixed_field U l
  let K := fixedField U
  let i := algebraMap K Qb
  have j (z) : φ z ∈ W.sub i ↔ (S.f z).2 ∈ V := by
    rw [← e]
    change φ z ∈ W.sub i ↔ S.γ (S.f z).2 ∈ U
    rw [← show K.fixingSubgroup = U from f,sub_iff,t,S.gal,IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x k => h ⟨x,k⟩,fun h x => h _ x.2⟩
  obtain ⟨σ,c⟩ := fixed_automorphism U l (S.γ g)
    (normal_image (G := { G := GalQ }) S.γ n)
  have y : W.act (φ (sec S g)) i = i.comp σ.toRingEquiv.toRingHom := by
    apply RingHom.ext
    intro x
    change W.gal (φ (sec S g)) (i x) = i (σ x)
    rw [t,← S.gal,sec_val]
    exact (c x).symm
  exact hilbert_step S h t q p k v j n b u m σ y η d

open GeneralLinearForms.MainStatements₂ (Langlands)
theorem original_hilbert (L : Langlands) {u : L.Z →ₜ* W.W}
    (P : Parameters.Clock (original L).datum A)
    (h : W.IsWeil) (o : GeneralLinearForms.Unique.Over P.γ)
    (p : W.IsQuotient L u) : Hilbert A :=
  weil_hilbert P h o (original_link L p).gal p.onto p.proper (original_below L p)

end WeilDescent

end ReturnComparison.Gaussian
