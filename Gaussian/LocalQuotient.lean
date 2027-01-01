import Gaussian.QuotientProjection

/-! The local Weil quotient on every genuine presentation, with
all ramification groups simultaneously and a determined kernel. -/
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

variable {x : α.Place} {y : β.Place} {spot : Spot}

variable {A : y.Completion} {B : x.Completion}

open QuaternionForms.Weil QuaternionForms.Weil.Numbers
variable [Fact (p : ℕ).Prime] {ι : Qbar →ₐ[ℚ] PadicAlgCl p}

def FilteredLocal (γ : Z →ₜ* GalQ) (B : x.Completion) (v : AlgebraicPrime)
    (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (w : x.D →ₜ* WeilGroup p) : Prop :=
  padicMark ι = v ∧ IsOpenQuotientMap w ∧
  (∀ u, pos u = WeilGroup.deg (w u) * Real.log p) ∧
  (∀ u : x.D, γ u = res ι (w u)) ∧
  (∀ u : x.D, w u = 1 ↔ γ u = 1) ∧
  ∀ s, (B.disc.ram s).map w.toMonoidHom = WeilGroup.ramificationGroup p s

theorem local_quotient (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v) :
    ∃ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (w : x.D →ₜ* WeilGroup p),
      FilteredLocal γ B v ι w := by
  obtain ⟨T,K,_,δ,ψ,i,r,b,e,k⟩ := quotient_presentation h a
  have t := towerAction a b r e
  obtain ⟨y,l,_⟩ := place_below b t x
  have o := (l.over t).mp n
  obtain ⟨_,_,_,A,d⟩ := presentation_data b k
  let C := (A.nonempty_completion y).some
  obtain ⟨ι,w,u,g⟩ := usual_place A d bijective_arithmetic o C
  let π := periodMap t l
  let f : x.D →ₜ* WeilGroup p :=
    ⟨(w : y.D →* WeilGroup p).comp (π : x.D →* y.D),w.continuous.comp π.continuous⟩
  have labels (z : x.D) : γ z = res ι (f z) := g (π z)
  have inj : Function.Injective (res ι) :=
    (restrict_injective ι).comp QuaternionForms.Local.gal_injective
  refine ⟨ι,f,detects_padic m f labels,?_,?_,labels,?_,?_⟩
  · exact w.toHomeomorph.isOpenQuotientMap.comp (period_quotient t l)
  · intro z
    exact (π.pos_map z).symm.trans (u.pos _)
  · intro z
    rw [labels,map_eq_one_iff _ inj]
  · intro s
    have := (Spot.cyclic n).discrete
    have := b.algClosed T.act.constants_le
    have eq := ramification_image (period_onto t l) (disc_descent t l C B) s
    rw [← u.ram s,← eq,Subgroup.map_map]

theorem local_upper {w : x.D →ₜ* WeilGroup p} (k : FilteredLocal γ B v ι w) (r : ℝ) :
    (geoRam B (r+1)).map γ.toMonoidHom = upperGroup p v r := by
  rw [upper_eq k.1 r,padicRam,← k.2.2.2.2.2,geoRam,Subgroup.map_map,Subgroup.map_map]
  congr 1
  exact MonoidHom.ext k.2.2.2.1

theorem intrinsic_upper (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v) (r : ℝ) :
    (geoRam B (r+1)).map γ.toMonoidHom = upperGroup p v r := by
  obtain ⟨_,_,l⟩ := local_quotient a h n B m
  exact local_upper l r

theorem local_faithful {w : x.D →ₜ* WeilGroup p}
    (k : FilteredLocal γ B v ι w) {u z : x.D} : w u = w z ↔ γ u = γ z := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,k.2.2.2.2.1]
  change γ (u.val⁻¹ * z.val) = 1 ↔ _
  rw [map_mul,map_inv,inv_mul_eq_one]

end ReturnComparison.Gaussian
