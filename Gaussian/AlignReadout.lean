import Gaussian.ChartIndependence

/-! Surjectivity and strict adjustment on the Galois quotient. -/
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
open GaussianFoundations.Lie QuaternionForms.Spin QuaternionForms.Cone
open ShtukaTheory QuaternionForms.Weil QuaternionForms.Weil.Numbers
namespace Coordinates
variable {D D' : Coordinates α} {E : α.Extension (.prod GalQ)}
variable {Z : Flow} {r : Flow.line × G →ₜ* Z} {χ : Z →ₜ* GalQ}
open GaussianFoundations.Motives (IsFrobenius eventually_inertia_subset)
open GaussianFoundations.Motives.Conductors Filter MeasureTheory

variable [α.Integral] (b : β.Extends α i (.fst _ G)) (d : δ.Extends α j (.fst _ H))
   {π : Flow.line × G →ₜ* GalQ} {ρ : Flow.line × H →ₜ* GalQ}

theorem readout_onto (R : D.Choices β i) (k : ∀ p, Reads π (finite b R p)) (a : GalQ) :
    ∃ g : Flow.line × G, g.1 = 1 ∧ π g = a := by
  obtain ⟨Z,r,m,χ,_,s,e,_⟩ := paired_level b π π
  subst π
  obtain ⟨κ,A⟩ := Integral.out m.X
  obtain ⟨S,⟨U,x,y⟩,z⟩ := A.crossing
  have data : Setting U κ S χ :=
    ⟨x,y,z,tests_large (fun p => level_tests b R m p (k p)) A⟩
  have := Zeros.riemann Main.riemann
  obtain ⟨w,t⟩ := setting_onto data a
  obtain ⟨v,u⟩ := s w
  exact ⟨(1,v.2),rfl,(time_trivial (χ.comp r) v).trans ((congrArg χ u).trans t)⟩

include b in
omit [CompactSpace G] [CompactSpace H] [IsTopologicalGroup H] [α.Integral] in
theorem adjust (e : ∀ t, f (i t) = j t) (k : Transports β δ f q)
    {g : Flow.line × G} (t : g.1 = 1)
    (h : ∀ z, ρ z * π g = π g * π (q z)) :
    ∃ (u : L →ₒ J) (w : (Flow.line × H) ≃ₜ* (Flow.line × G)),
      (∀ v, u (i v) = j v) ∧ Transports β δ u w ∧ ∀ v, π (w v) = ρ v := by
  let c : (Flow.line × G) ≃ₜ* (Flow.line × G) :=
    ⟨MulAut.conj g,continuous_const.mul continuous_id |>.mul continuous_const,
      continuous_const.mul continuous_id |>.mul continuous_const⟩
  refine ⟨f.comp (β g),q.trans c,fun x => ?_,⟨fun x => ?_,fun x v => ?_⟩,fun x => ?_⟩
  · change f (β g (i x)) = _
    rw [b.apply_map]
    simpa [t] using e x
  · change (g * q x * g⁻¹).1 = _
    simp [t,k.1]
  · change δ x (f (β g v)) = f (β g (β (g * q x * g⁻¹) v))
    rw [k.2,← β.mul_apply,← β.mul_apply,inv_mul_cancel_right]
  · change π (g * q x * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,← h,mul_inv_cancel_right]

end Coordinates
end ClosureComparison
end ReturnComparison.Gaussian
