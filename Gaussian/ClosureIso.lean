import Gaussian.ClosureTopology

/-! An embedding of algebraically closed translation fields over a
fixed base induces a unique topological group isomorphism over time. -/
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

def Transports (β : Translations L (Flow.line × G)) (δ : Translations J (Flow.line × H))
    (f : L →ₒ J) (q : (Flow.line × H) ≃ₜ* (Flow.line × G)) : Prop :=
  (∀ s, (q s).1 = s.1) ∧ ∀ s x, δ s (f x) = f (β (q s) x)

omit [CompactSpace G] [CompactSpace H] in
theorem inverse_field [AlgClosed L] (b : β.Extends α i (.fst _ G))
    (d : δ.Extends α j (.fst _ H)) (e : ∀ t, f (i t) = j t) :
    ∃ g : J →ₒ L, (∀ t, g (j t) = i t) ∧ LeftInverse g f ∧ RightInverse g f := by
  obtain ⟨g,r⟩ := lift_field d i
  obtain ⟨a,_,l⟩ := b.conjugate (.id L) (g.comp f) (by simp [r,e])
  let k := (β a⁻¹).comp g
  have m : LeftInverse k f := by
    intro z
    change β a⁻¹ (g (f z)) = z
    rw [show g (f z) = β a z from l z]
    simp
  exact ⟨k,fun t => by rw [← e]; exact m _,m,fun u => k.injective (m _)⟩

theorem unique_transport [AlgClosed L] (b : β.Extends α i (.fst _ G))
    (d : δ.Extends α j (.fst _ H)) (e : ∀ t, f (i t) = j t) :
    ∃! q, Transports β δ f q := by
  obtain ⟨g,t,l,r⟩ := inverse_field b d e
  obtain ⟨q,p,h⟩ := induced b d e
  obtain ⟨s,u,k⟩ := induced d b t
  have one : LeftInverse s q := fun a => δ.eq_of_apply fun z =>
    g.injective (by
      have eq := h a (g z)
      rw [r] at eq
      rw [← k,eq,l]
    )
  have two : RightInverse s q := fun a => β.eq_of_apply fun z =>
    f.injective (by
      have eq := k a (f z)
      rw [l] at eq
      rw [← h,eq,r])
  let y : (Flow.line × H) ≃ₜ* (Flow.line × G) :=
    { toFun := q
      invFun := s
      left_inv := one
      right_inv := two
      map_mul' := map_mul q
      continuous_toFun := induced_continuous p h
      continuous_invFun := induced_continuous u k }
  refine ⟨y,⟨p,h⟩,fun v m => ?_⟩
  ext a : 1
  exact β.eq_of_apply fun z => f.injective ((m.2 a z).symm.trans (h a z))

end ClosureComparison
end ReturnComparison.Gaussian
