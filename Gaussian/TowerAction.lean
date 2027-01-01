import Gaussian.Inclusions
import GaussianModel.QuaternionForms.Cone.GaloisExtensionPlaces

/-! Specializations and stabilizers in arbitrary restrictions. The
original Extends.map_periods has target the line. Here both ends
may have nontrivial, even infinite, time-zero groups. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations
open GaussianFoundations.Motives.Conductors (Setting)
open QuaternionForms.Cone
open scoped ENNReal

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z}
  {p : Nat.Primes} {j : ℕ} {v : AlgebraicPrime}

open QuaternionForms QuaternionForms.Translations GaussianFoundations.Laurent

variable {L : Type} [CField L] {α : Translations L Z} {o : α.Place}

open GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto)

variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

structure TowerAction (α : Translations L Z) (β : Translations K Y) (q : Onto Z Y)
    (i : K →ₒ L) : Prop where
  constants (c) : c ∈ consts L ↔ ∃ d ∈ consts K, i d = c
  act (z : Z) (c) : α z (i c) = i (β (q z) c)
  fixed (c) : c ∈ range i ↔ ∀ z, q z = 1 → α z c = c

theorem towerAction (a : φ.PresentsCover N α) (b : ψ.PresentsCover M β)
    (r : Restricts N M q) (e : OverMap φ ψ i) : TowerAction α β q i :=
  ⟨overMap_consts a b e,overMap_act a b r e,overMap_fixed a b r e⟩

namespace TowerAction
variable (t : TowerAction α β q i)
include t

theorem galois : (α.action q.hom.toMonoidHom.ker).Over i := by
  refine ⟨fun {x} => ?_,sameConstants fun x m =>
    (t.constants x |>.mp m).imp fun _ => And.right⟩
  rw [t.fixed x]
  constructor
  · exact fun h g => h _ g⁻¹.2
  · intro h z e
    have h' : α z⁻¹⁻¹ x = x := h (⟨z,e⟩ : q.hom.toMonoidHom.ker)⁻¹
    rwa [inv_inv] at h'

variable {E' : Type} [OpField E']

def down (x : Special L E') : Special K E' :=
  x.comp i fun a m => x.finite.const_mem ((t.constants _).mpr ⟨a,m,rfl⟩)

theorem down_apply (x : Special L E') (a : K) : t.down x a = x (i a) :=
  Special.comp_apply ..

theorem lift_equality (x y : Special L E') (z : Z)
    (h : ∀ a, y (i a) = x (i (β (q z) a))) :
    ∃ u, q u = q z ∧ ∀ a, y a = x (α u a) := by
  have := restriction_kernel_compact q
  obtain ⟨g,k⟩ := t.galois.conjugate_special (Subring.ext t.constants) (α.shift z x) y
    (fun a => by simpa [t.act] using h a)
  refine ⟨g.val⁻¹ * z,?_,fun a => ?_⟩
  · have b : q.hom g.val = 1 := g.property
    change q.hom _ = q.hom _
    rw [map_mul,map_inv,b,inv_one,one_mul]
  · rw [α.mul_apply]
    exact ((k a).2).trans (Special.comp_apply ..)

theorem periods (x : Special L E') :
    (α.periods x).map q.hom.toMonoidHom = β.periods (t.down x) := by
  apply le_antisymm
  · rintro _ ⟨u,h,rfl⟩ a
    change t.down x (β (q u) a) = t.down x a
    rw [t.down_apply,t.down_apply,← t.act]
    exact h _
  · intro u h
    obtain ⟨z,rfl⟩ := q.surjective u
    obtain ⟨v,k,l⟩ := t.lift_equality x x z fun a => by
      rw [← t.down_apply,← t.down_apply]
      exact (h a).symm
    exact ⟨v,fun a => (l a).symm,k⟩

end TowerAction

end ReturnComparison.Gaussian
