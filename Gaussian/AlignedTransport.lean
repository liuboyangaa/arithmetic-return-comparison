import Gaussian.ChangeField

/-! Building the transport on marked primes from the original
restriction relation and correcting its projection by one inner action. -/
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

variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {N : Cover Θ Z}
  {φ : OpsIn L Λ}
  {Y : Flow} {K : Type} [CField K] {β : Translations K Y} {ψ : OpsIn K Λ}
  {M : Cover Θ Y} {q : Onto Z Y} {i : K →ₒ L}

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open GaussianFoundations.Places
variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω]
  {R : Realisation N Ω} {u : Ω.Place} {E' : Type} [OpField E']

open LanglandsGroupTheory
open Maass.Legs (CoverPoint)
namespace Spectrum
open MulAction
variable {z z' : Z} {H J : Subgroup GalQ} {T : Subgroup Z}

variable {n m : ℕ} {b : Branch}

variable {δ : Y →ₜ* GalQ} {d : GalQ} {f : Z →ₜ* Y}
  {Λ' : Lin} [World Λ'] {Θ' : Theta Λ'} {M' : Cover Θ' Y} {ψ' : OpsIn K Λ'}

variable [Integers.Large Λ]

def innerMap (g : Z) : Z →ₜ* Z :=
  ⟨(MulAut.conj g).toMonoidHom,show Continuous (fun z => g * z * g⁻¹) by fun_prop⟩

theorem inner_transport (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (g : Z) : Transports α γ α γ (innerMap g) (γ g) := by
  refine ⟨fun z => ?_,fun b z m => ?_⟩
  · change γ (g * z * g⁻¹) * γ g = _
    simp [mul_assoc]
  obtain ⟨e,x,l,k,r⟩ := m
  have A := all_points a h b.p
  obtain ⟨f,u,_⟩ := A.2.2.2.1
  have n := (A.2.2.2.2 f u).1 ⟨g • x,l.smul g⟩
  have j := marks_move k n
  refine ⟨show Z.pos (g * z * g⁻¹) = Real.log b.p by simp [e],g • x,l.smul g,?_,?_⟩
  · rw [j] at n
    exact n
  · exact x.mem_D_smul.mpr (show g⁻¹ * (g * z * g⁻¹) * g ∈ x.D by simpa [mul_assoc] using r)

theorem restriction_transport (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ.PresentsCover M β) (k : CoversGal M δ) (r : Restricts N M q) :
    ∃! d, Transports α γ β δ q.hom d := by
  obtain ⟨d,e,u⟩ := on_morphism k h (restriction_morphism r)
  obtain ⟨i,p,_⟩ := overMap_exists a c r
  have t := towerAction a c r p
  refine ⟨d,⟨e,fun b z l => ?_⟩,fun _ m => u _ m.compatible⟩
  obtain ⟨g,x,m,f,n⟩ := l
  obtain ⟨y,bw,_⟩ := place_below c t x
  have w := (bw.over t).mp m
  have A := all_points c k b.p
  obtain ⟨F,j,_⟩ := A.2.2.2.1
  have l := (A.2.2.2.2 F j).1 ⟨y,w⟩
  have eq := place_transport t bw e f l
  rw [eq] at l
  exact ⟨(q.pos_hom z).trans g,y,w,l,(bw.periods t).le ⟨_,n,rfl⟩⟩

theorem aligned_transport (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (c : ψ.PresentsCover M β) (k : CoversGal M δ) (le : M.field ≤ N.field) :
    ∃ f : Z →ₜ* Y, Transports α γ β δ f 1 := by
  obtain ⟨q,r⟩ := exists_restricts N M le
  obtain ⟨d,t,_⟩ := restriction_transport a h c k r
  obtain ⟨g,e⟩ := cover_onto k d⁻¹
  have j := inner_transport c k g
  refine ⟨(innerMap g).comp q.hom,fun z => ?_,fun b z m => ?_⟩
  · have w := j.compatible (q z)
    rw [e] at w
    rw [mul_one,one_mul]
    change δ (innerMap g (q z)) = γ z
    apply mul_left_cancel (a := d)
    have w' := congrArg (fun y => d * y * d) w
    simpa [mul_assoc,t.compatible z] using w'
  have r := j.lift _ _ (t.lift b z m)
  rw [e] at r
  have eq : (b.move d).move d⁻¹ = b.move 1 := by simp [Branch.move]
  rw [eq] at r
  exact r

end Spectrum

end ReturnComparison.Gaussian
