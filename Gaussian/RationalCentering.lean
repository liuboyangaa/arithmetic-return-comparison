import Gaussian.AtomSchur

/-! Time and compact coordinates directly on the rational field
subgroup on which the positive semiring comparison acts. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent
open GeneralLinearForms.Unique GaussianFoundations NumberField Function LocalLanglandsTheory Filter
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Parameters Spectrum
open ModelCorollaries.Statement (Rep)
open scoped Classical
variable {W : Candidate} {D D' : LocalLanglandsTheory.Datum} {A B : Cpt}
  (S : Parameters.Clock D A) (T : Parameters.Clock D' B)
  {φ : D.Z →ₜ* W.W} {n d : ℕ}
  {G : Type} [Group G] [TopologicalSpace G]

abbrev RationalGroup (D : LocalLanglandsTheory.Datum) := fieldGroup D baseQ

def atBase (D : LocalLanglandsTheory.Datum) : D.Z →ₜ* RationalGroup D :=
  ⟨(MonoidHom.id D.Z).codRestrict _ (base_mem D),continuous_id.subtype_mk _⟩

def basePart : RationalGroup D →ₜ* A := (compactPart S).comp (incl _)
def baseTick : Time →ₜ* RationalGroup D := (atBase D).comp (tick S)
def baseSection : A →ₜ* RationalGroup D := (atBase D).comp (sec S)

theorem base_split (x : RationalGroup D) :
    baseTick S (S.f x.val).1 * baseSection S (basePart S x) = x :=
  Subtype.ext (tick_sec S _)

theorem base_retract (x : A) : basePart S (baseSection S x) = x :=
  congrArg Prod.snd (sec_val S x)

theorem base_central (t : Time) (y : RationalGroup D) :
    y * baseTick S t = baseTick S t * y := by
  apply Subtype.ext
  change y.val * tick S t = tick S t * y.val
  apply S.f.injective
  rw [map_mul,map_mul,tick_val]
  exact Prod.ext (mul_comm _ _) (show (S.f y.val).2 * 1 = 1 * (S.f y.val).2 by simp)

theorem centering (ρ : Rep (RationalGroup D) n) (a : Atom (of_rep ρ))
    (e : ∃ m : ℕ, m ≠ 0 ∧ ∀ y, (ρ y).val.det ^ m = 1) (x : RationalGroup D) :
    ρ x = ρ (baseSection S (basePart S x)) := by
  conv_lhs => rw [← base_split S x,map_mul,kill_central_line ρ a e _ (base_central S),one_mul]

end WeilDescent
end ReturnComparison.Gaussian
