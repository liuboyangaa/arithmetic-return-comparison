import Gaussian.FieldExtension

/-! The stabilizer of the restriction of a conjugacy orbit. Compare
it with the fixed points of the induced action on the kernel center.
The latter can be tested on one lift of each Weil element. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique (Cpt Der Hilbert pre IsOpenNormal)
open GaussianFoundations
open GaussianFoundations.Motives (GalQ)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open LocalLanglandsTheory NumberField Function
open Parameters Realization OpenGroups
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {φ : D.Z →ₜ* W.W} {φ' : D'.Z →ₜ* W.W}

open GaussianFoundations.Zeros (URep)
open scoped Classical

variable {e v : fieldGroup D i ≃ₜ* fieldGroup D' i}
    {f : D.Z ≃ₜ* D'.Z} {w : A ≃ₜ* B}

def fixedKernel (D' : Datum) (φ' : D'.Z →ₜ* W.W) (i : K →+* Qb) : Subgroup D'.Z :=
  φ'.toMonoidHom.ker ⊓ Subgroup.centralizer (fieldGroup D' i : Set D'.Z)

def WeilInvariants {H : Type} [Group H] [TopologicalSpace H] (ψ : H →ₜ* W.W)
    (i : K →+* Qb) (d : H) : Prop :=
  d ∈ ψ.toMonoidHom.ker ⊓ Subgroup.centralizer (ψ.toMonoidHom.ker : Set H) ∧
    ∀ w ∈ W.sub i, ∃ y, ψ y = w ∧ y*d = d*y

omit [NumberField K] in
theorem fixed_iff {d : D'.Z} : d ∈ fixedKernel D' φ' i ↔
    φ' d = 1 ∧ ∀ x ∈ fieldGroup D' i, x*d = d*x := Iff.rfl

omit [NumberField K] in
theorem kernel_in_field (t : ∀ z, W.gal (φ' z) = D'.gal z) (i : K →+* Qb)
    {d : D'.Z} (k : φ' d = 1) : d ∈ fieldGroup D' i := by
  intro a
  rw [← t,k,map_one]
  rfl

omit [NumberField K] in
theorem weil_fixed (t : ∀ z, W.gal (φ' z) = D'.gal z) (s : Surjective φ')
    {d : D'.Z} : d ∈ fixedKernel D' φ' i ↔ WeilInvariants φ' i d := by
  constructor
  · rintro ⟨u,l⟩
    refine ⟨⟨u,fun x k => l x (kernel_in_field t _ k)⟩,fun w h => ?_⟩
    obtain ⟨y,rfl⟩ := s w
    exact ⟨y,rfl,l y ((on_sub t i y).mp h)⟩
  · rintro ⟨⟨u,l⟩,q⟩
    refine ⟨u,fun x k => ?_⟩
    obtain ⟨y,p,r⟩ := q (φ' x) ((on_sub t i x).mpr k)
    have h : x*y⁻¹ ∈ φ'.toMonoidHom.ker := by
      change φ' (x*y⁻¹) = 1
      rw [map_mul,map_inv,p,mul_inv_cancel]
    calc
      x*d = (x*y⁻¹)*(y*d) := by group
      _ = d*x := by rw [r,← mul_assoc,l _ h]; group

omit [NumberField K] in
theorem fixed_closed [T2Space D'.Z] : IsClosed (fixedKernel D' φ' i : Set D'.Z) :=
  (isClosed_eq φ'.continuous continuous_const).inter
    (Set.isClosed_centralizer (fieldGroup D' i : Set D'.Z))

omit [NumberField K] in
theorem conjugator_fibre {y d : D'.Z} (p : φ' y = 1) (q : φ' d = 1)
    (r : ∀ z, (v z).val = y * (e z).val * y⁻¹) :
    (∀ z, (v z).val = d * (e z).val * d⁻¹) ↔ y⁻¹*d ∈ fixedKernel D' φ' i := by
  rw [fixed_iff]
  constructor
  · intro s
    refine ⟨by rw [map_mul,map_inv,p,q,inv_one,one_mul],fun x k => ?_⟩
    obtain ⟨z,b⟩ := e.surjective ⟨x,k⟩
    have w : (e z).val = x := congrArg Subtype.val b
    have j := (r z).symm.trans (s z)
    rw [w] at j
    calc
      x*(y⁻¹*d) = y⁻¹*(y*x*y⁻¹)*d := by group
      _ = y⁻¹*d*x := by rw [j];group
  · rintro ⟨_,a⟩ z
    rw [r]
    calc
      y * (e z).val * y⁻¹ = y * ((e z).val * (y⁻¹*d)) * d⁻¹ := by group
      _ = d * (e z).val * d⁻¹ := by rw [a _ (e z).2];group

end WeilDescent

end ReturnComparison.Gaussian
