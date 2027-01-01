import Gaussian.CompactImplement

/-! Projection to the actual arithmetic quotient eliminates the last
local ambiguity. The correcting conjugator is chosen inside the
compact part of the global target. -/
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

def Reads (π : Flow.line × G →ₜ* GalQ)
    (r : (WeilGroup p × S3) →ₜ* Flow.line × G) : Prop :=
  ∃ ι : Qbar →ₐ[ℚ] PadicAlgCl p, ∀ t a, π (r (t,a)) = res ι t

theorem cancel_arithmetic [T2Space G]
    {π : Flow.line × G →ₜ* GalQ} {r s : (WeilGroup p × S3) →ₜ* Flow.line × G}
    (hr : Reads π r) (hs : Reads π s)
    (d : ∀ t a, Flow.line.pos (r (t,a)).1 = WeilGroup.deg t * Real.log p)
    {g : Flow.line × G} (z : g.1 = 1) {γ : WeilGroup p ≃ₜ* WeilGroup p}
    (k : ∀ t, WeilGroup.deg (γ t) = WeilGroup.deg t)
    (m : ∀ t u, s (t,u) * g = g * r (γ t,u)) :
    ∃ y : Flow.line × G, y.1 = 1 ∧ ∀ x, s x * y = y * r x := by
  obtain ⟨ι,a⟩ := hr
  obtain ⟨τ,b⟩ := hs
  obtain ⟨σ,h⟩ := arithmetic_conjugator ι τ (π g) γ (fun t => by
    simpa only [map_mul,a,b] using congrArg π (m t 1))
  let f : (WeilGroup p × S3) →ₜ* G := ⟨(MonoidHom.snd _ _).comp r.toMonoidHom,
    show Continuous (fun x => (r x).2) from r.continuous.snd⟩
  obtain ⟨x,q⟩ := implement_all f σ
  refine ⟨g * (1,x),by simp [z],?_⟩
  rintro ⟨t,u⟩
  rw [← mul_assoc,m,mul_assoc,mul_assoc g]
  apply congrArg (g * ·)
  apply Prod.ext
  · simp only [Prod.fst_mul,mul_one,one_mul]
    exact line_injective (by rw [d,d,k])
  obtain ⟨v,_,e,c⟩ := q t u
  obtain rfl : v = γ t := QuaternionForms.Local.gal_injective (e.trans (h t).symm)
  exact c

end ClosureComparison
end ReturnComparison.Gaussian
