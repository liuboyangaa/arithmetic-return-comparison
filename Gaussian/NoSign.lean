import Gaussian.ProductNormalization

/-! Over a fixed completion the group-theoretic sign vanishes.
After a single conjugation in the global group the comparison is
the identity on S3 and a degree-preserving automorphism on Weil. -/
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
  {P : Largest C}
open GaussianFoundations.Lie QuaternionForms.Spin

abbrev GoodChart (p : Nat.Primes) (T : Largest C) (w : T.M.G ≃ₜ* WeilGroup p × S3) :=
  (∀ t, (w t).2 = T.Y.rot t) ∧
  (∀ t, QuaternionForms.pos t = WeilGroup.deg (w t).1 * Real.log p)

omit [CompactSpace G] in
theorem no_sign (b : β.Extends α i (.fst _ G)) (p : Nat.Primes)
    (U : Translations.Embedding β i T) (V : Translations.Embedding β i P)
    (inj : Injective V.ι)
    {w : T.M.G ≃ₜ* WeilGroup p × S3} {z : P.M.G ≃ₜ* WeilGroup p × S3}
    (h : GoodChart p T w) (l : GoodChart p P z) :
    ∃ (y : Flow.line × G) (γ : WeilGroup p ≃ₜ* WeilGroup p), y.1 = 1 ∧
      (∀ t, WeilGroup.deg (γ t) = WeilGroup.deg t) ∧
      ∀ t u, V.ι (z.symm (t,u)) * y = y * U.ι (w.symm (γ t,u)) := by
  obtain ⟨d,g,a,eg,m⟩ := model_change b U V inj
  obtain ⟨γ,k⟩ := product_form d w z h.1 l.1 (fun x => (m x).2.1)
  let y := g * U.ι (w.symm (1,a))
  refine ⟨y,γ,?_,fun t => ?_,absorb U V (fun t => (m t).1) k⟩
  · have r : QuaternionForms.pos (w.symm (1,a)) = 0 := by
      rw [h.2,w.apply_symm_apply]
      simp [WeilGroup.deg]
    apply line_injective
    rw [show y.1 = g.1 * (U.ι (w.symm (1,a))).1 from rfl,eg,one_mul,U.fst]
    exact (T.M.π.pos_map _).trans r
  · have e := (m (z.symm (t,1))).2.2
    rw [h.2,l.2,k,w.apply_symm_apply,z.apply_symm_apply] at e
    exact_mod_cast mul_right_cancel₀ (QuaternionForms.Cone.log_prime_pos p).ne' e

end ClosureComparison
end ReturnComparison.Gaussian
