import Gaussian.CyclicSums

noncomputable section
namespace ReturnComparison.Gaussian
namespace CyclicLift
open GeneralLinearForms.Unique GaussianFoundations Function Set Filter Topology
open LocalLanglandsTheory NumberField
open Parameters Spectrum WeilDescent WeilDescent.Native Twisted
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
    (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
    {Z Z' : Type} [Group Z] [Group Z'] {H : Subgroup Z} {H' : Subgroup Z'}
    {V : Subgroup GQ} {γ : Z →* GQ} {δ : Z' →* GQ}

variable {ψ : GQ → ℂ}
  {u : positive (fieldGroup D i)} {v : positive (fieldGroup D' i)}
  [Fintype (D.Z ⧸ fieldGroup D i)] [Fintype (D'.Z ⧸ fieldGroup D' i)]

variable {R : A → B → Prop}
open GaussianFoundations.Motives (GalQ)

def LinkedAt (S : Parameters.Clock D A) (T : Parameters.Clock D' B) (R : A → B → Prop)
    (x : D.Z) (y : D'.Z) : Prop :=
  (S.f x).1 = (T.f y).1 ∧ R (S.f x).2 (T.f y).2

theorem at_link {f : D.Z → ℂ} {g : D'.Z → ℂ}
    (h : CompleteTests D) (l : CompleteTests D') {e : Matching D D' baseQ}
    (a : Parameters.Preserves e) (r : tables S ⊆ tables T)
    (j : ∀ x y, R x y → Rel S.frobenius T.frobenius x y)
    (k : IsUnitaryRepCharacter f) (b : IsUnitaryRepCharacter g)
    (p : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Test baseQ, s.p = p →
      f (s.value D).val = g (s.value D').val)
    {x : D.Z} {y : D'.Z} (m : LinkedAt S T R x y) : f x = g y := by
  let F : positive (RationalGroup D) := ⟨_,restriction_positive k baseQ⟩
  let G : positive (RationalGroup D') := ⟨_,restriction_positive b baseQ⟩
  have d : e F = G := l.1 ((a F).trans (recordings_eq.mpr p))
  have z := label_value S T h l a r (x := atBase D x) (y := atBase D' y)
    m.1 (j _ _ m.2) F
  rw [d] at z
  exact z

theorem sum_link (h : CompleteTests D) (l : CompleteTests D') {e : Matching D D' baseQ}
    (a : Parameters.Preserves e) (r : tables S ⊆ tables T)
    (j : ∀ x y, R x y → Rel S.frobenius T.frobenius x y)
    (b : UniformLifts u v) (z : Line (fixing i) ψ)
    {x : D.Z} {y : D'.Z} (m : LinkedAt S T R x y) :
    total (fieldGroup D i) (galmap D) ψ (extendZero u) x =
    total (fieldGroup D' i) (galmap D') ψ (extendZero v) y :=
  at_link S T h l a r j
    (total_repr (field_open D i) (at_field D i) z (zero_char u))
    (total_repr (field_open D' i) (at_field D' i) z (zero_char v))
    (sums_uniform z b) m

end CyclicLift
end ReturnComparison.Gaussian
