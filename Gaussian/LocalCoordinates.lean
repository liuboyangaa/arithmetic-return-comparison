import Gaussian.ClosureGround

/-! One system of local coordinates, chosen on the base alone.
In particular no global closure occurs among its parameters. -/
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
open QuaternionForms.Cone QuaternionForms.Spin

structure Coordinates (α : Translations K Flow.line) where
  place : Spot → α.Place
  above (s) : (place s).IsOver s
  cmp (s) : (place s).Completion
  top (s) : Largest (cmp s)
  real : (top none).M.G ≃ₜ* WeilReal
  pin_image : (top none).Y.image (QuaternionForms.inertia (top none).M.G) = pin
  real_image (σ) : (real σ).1.1 = (top none).Y.u σ
  adic (p : Nat.Primes) : (top p).M.G ≃ₜ* WeilGroup p × S3
  rotation (p : Nat.Primes) (σ) : (adic p σ).2 = (top p).Y.rot σ
  adic_image (p : Nat.Primes) (σ) : WeilGroup.weilToQuaternion (adic p σ) = (top p).Y.u σ

theorem coordinates [α.Integral] (a : α.Hypothesis) : Nonempty (Coordinates α) := by
  obtain ⟨_,k⟩ := α.arithmetic
  choose o e using k.exists_place
  let t (s : Spot) := (k.nonempty_completion (o s)).some
  obtain ⟨d,r,p,h⟩ := exists_largest_infinity (t none) a.infinity (e none)
  let c (s : Spot) : Largest (t s) :=
    Option.rec d (fun v => (a.largest (t v) (e v)).some) s
  choose w m using fun v : Nat.Primes => a.exists_product (c v) (e v)
  exact ⟨o,e,t,c,r,p,h,w,fun v x => (m v x).1,fun v x => (m v x).2⟩

end ClosureComparison
end ReturnComparison.Gaussian
