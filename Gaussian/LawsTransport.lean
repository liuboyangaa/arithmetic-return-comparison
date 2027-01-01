import Gaussian.PullFactors

/-! All eight clauses, including the ramified Euler factors, signs,
analytic continuation and Artin condition. The only clause that
uses the alignment of complex embeddings is inf. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

  {ρ : D'.Z → Mat n} {Y : RealIsobaricSum K} {a : Multiset ℂ}

namespace Similar
variable (S : Similar D D')

theorem laws (a : S.Oriented ε) (h : D'.Laws ε) : D.Laws ε where
  par Y k m := by
    obtain ⟨ρ,l⟩ := h.par Y k m
    exact ⟨_,S.attached l⟩
  aut n ρ k := by
    obtain ⟨Y,l⟩ := h.aut n (ρ ∘ S.q.symm) (S.symm.rep k)
    exact ⟨Y,S.symm.attached_iff.mpr l⟩
  unique n m ρ τ r t b x e := by
    have l := h.unique n m _ _ (S.symm.rep r) (S.symm.rep t) (by
      filter_upwards [b] with v hv
      obtain ⟨c,y,z⟩ := hv
      exact ⟨c,S.symm.unr y,S.symm.unr z⟩) (S.q x) ((S.field _).mp e)
    simpa [symm] using l
  good n ρ Y g v d u := S.symm.unr_iff.mpr (h.good n _ Y (S.symm.attached g) v d u)
  inf n ρ Y l k t x u ζ e := by
    have m := h.inf n _ Y l (S.symm.attached k) t (S.b * S.q x) u ζ e
    rw [← a x,← S.adjust _ _ _ (S.line u)] at m
    simpa [symm] using m
  equation n ρ k := by
    obtain ⟨b,μ,T,C,η,Λ,f,s,l⟩ := h.equation n _ (S.symm.rep k)
    refine ⟨b,μ,T,C,η,Λ,fun v => ?_,?_,l⟩
    · simpa [Function.comp_def,symm] using S.factor (f v)
    · simpa [Function.comp_def,symm] using S.signs s
  artin n ρ Y k r l := by
    obtain ⟨A,m⟩ := h.artin n _ Y (S.symm.attached k) r l
    refine ⟨A,fun x e v => ?_⟩
    have b := m (S.q x) ((S.field _).mp e) (by rwa [S.lies])
    simpa [symm] using b
  sep := h.sep

theorem laws_iff (a : S.Oriented ε) : D.Laws ε ↔ D'.Laws ε :=
  ⟨S.symm.laws (S.oriented_symm a),S.laws a⟩

theorem langlands_iff (a : S.Aligned) : D.IsLanglands ↔ D'.IsLanglands :=
  ⟨fun h _ _ _ ε => (S.laws_iff (S.oriented a ε)).mp (h _ ε),
   fun h _ _ _ ε => (S.laws_iff (S.oriented a ε)).mpr (h _ ε)⟩

end Similar
end Parameters

end ReturnComparison.Gaussian
