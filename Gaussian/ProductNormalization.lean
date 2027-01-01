import Gaussian.LocalModelChange

/-! The geometric rotation condition rules out the central sign
allowed by the abstract group. An inner adjustment then leaves the
spin factor pointwise fixed. -/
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
  {o2 : α.Place} {C2 : o2.Completion} {P : Largest C2}
open GaussianFoundations.Lie QuaternionForms.Spin

open LocalRigidity

theorem product_form {p : Nat.Primes} (d : P.M.G ≃ₜ* T.M.G)
    (w : T.M.G ≃ₜ* WeilGroup p × S3) (z : P.M.G ≃ₜ* WeilGroup p × S3)
    (h : ∀ t, (w t).2 = T.Y.rot t) (l : ∀ t, (z t).2 = P.Y.rot t)
    {a : S3} (k : ∀ t, T.Y.rot (d t) = a * P.Y.rot t * a⁻¹) :
    ∃ γ : WeilGroup p ≃ₜ* WeilGroup p, ∀ t u,
      d (z.symm (t,u)) = w.symm (γ t,a * u * a⁻¹) := by
  let e := z.symm.trans (d.trans w)
  refine ⟨onWeil e,fun t u => w.injective ?_⟩
  rw [w.apply_symm_apply]
  apply Prod.ext
  · exact factors e t u
  · rw [h,k,← l,z.apply_symm_apply]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem absorb {p : Nat.Primes} (U : Translations.Embedding β i T)
    (V : Translations.Embedding β i P)
    {d : P.M.G ≃ₜ* T.M.G} {g : Flow.line × G}
    {w : T.M.G ≃ₜ* WeilGroup p × S3} {z : P.M.G ≃ₜ* WeilGroup p × S3}
    {a : S3} {γ : WeilGroup p ≃ₜ* WeilGroup p}
    (m : ∀ t, V.ι t * g = g * U.ι (d t))
    (k : ∀ t u, d (z.symm (t,u)) = w.symm (γ t,a * u * a⁻¹)) (t) (u) :
    V.ι (z.symm (t,u)) * (g * U.ι (w.symm (1,a))) =
      (g * U.ι (w.symm (1,a))) * U.ι (w.symm (γ t,u)) := by
  rw [← mul_assoc,m,k,mul_assoc g,mul_assoc g,← map_mul U.ι,← map_mul U.ι,
    ← map_mul w.symm,← map_mul w.symm]
  simp [mul_assoc]

end ClosureComparison
end ReturnComparison.Gaussian
