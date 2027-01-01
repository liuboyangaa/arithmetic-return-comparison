import Gaussian.PadicConjugator

/-! A p-adic Galois conjugator, which need not lie in the Weil group,
can nevertheless be implemented on every continuous compact target.
Projection of a closed set with compact fibres of fixed degree supplies
one conjugator for all inputs at once. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
  {o : α.Place} {C : o.Completion} {T : Largest C}
  {o' : α.Place} {B : o'.Completion} {P : Largest B}
open GaussianFoundations.Lie QuaternionForms.Spin

open ShtukaTheory QuaternionForms.Weil QuaternionForms.Weil.Numbers
variable {p : Nat.Primes} [Fact (p : ℕ).Prime]

variable [T2Space G] (f : (WeilGroup p × S3) →ₜ* G)

def Implements (f : (WeilGroup p × S3) →ₜ* G)
    (σ : PadicAbsoluteGaloisGroup p) (g : G) (w : WeilGroup p) (a : S3) : Prop :=
  ∃ v : WeilGroup p, WeilGroup.deg v = WeilGroup.deg w ∧
    WeilGroup.gal v = σ * WeilGroup.gal w * σ⁻¹ ∧ f (v,a) * g = g * f (w,a)

omit [CompactSpace G] in
theorem implements_closed (w : WeilGroup p) (a : S3) :
    IsClosed {x : PadicAbsoluteGaloisGroup p × G | Implements f x.1 x.2 w a} := by
  let V := {v : WeilGroup p | WeilGroup.deg v = WeilGroup.deg w}
  have : CompactSpace V := isCompact_iff_compactSpace.mp (isCompact_deg _)
  let Z := {x : (PadicAbsoluteGaloisGroup p × G) × V |
    WeilGroup.gal x.2.val = x.1.1 * WeilGroup.gal w * x.1.1⁻¹ ∧
      f (x.2.val,a) * x.1.2 = x.1.2 * f (w,a)}
  have c : IsClosed Z := by
    have v := QuaternionForms.Local.Fields.continuous_gal (p := p)
    apply IsClosed.inter
    · exact isClosed_eq (v.comp (continuous_subtype_val.comp continuous_snd)) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have e : {x : PadicAbsoluteGaloisGroup p × G | Implements f x.1 x.2 w a} =
      Prod.fst '' Z := by
    ext x
    constructor
    · rintro ⟨v,d,l,k⟩
      exact ⟨(x,⟨v,d⟩),⟨l,k⟩,rfl⟩
    · rintro ⟨⟨x,v⟩,m,rfl⟩
      exact ⟨v.val,v.property,m⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace Z c

theorem implement_all (σ : PadicAbsoluteGaloisGroup p) :
    ∃ g : G, ∀ w a, Implements f σ g w a := by
  let Z := ⋂ w, ⋂ a, {x : PadicAbsoluteGaloisGroup p × G | Implements f x.1 x.2 w a}
  have c := isClosedMap_fst_of_compactSpace Z (isClosed_iInter fun w =>
    isClosed_iInter (implements_closed f w))
  have q : σ ∈ Prod.fst '' Z := by
    refine QuaternionForms.Local.denseRange_gal.induction_on σ c ?_
    intro x
    refine ⟨(WeilGroup.gal x,f (x,1)),mem_iInter.mpr (fun w => mem_iInter.mpr fun a =>
      ⟨x*w*x⁻¹,?_,?_,?_⟩),rfl⟩
    · simp
    · simp
    · rw [← map_mul,← map_mul]
      simp [Prod.mk_mul_mk]
  obtain ⟨⟨y,g⟩,m,rfl⟩ := q
  exact ⟨g,fun w a => mem_iInter.mp (mem_iInter.mp m w) a⟩

end ClosureComparison
end ReturnComparison.Gaussian
