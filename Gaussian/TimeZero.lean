import Gaussian.LocalQuotient

/-! Recover the upper-numbering mixture at time zero on every
measurable set avoiding the identity. -/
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

open QuaternionForms.Ram
variable {U : Set GalQ}

theorem shift_breaks (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (0:ℝ), f (s-1)) = ∫⁻ r in Ioi (-1:ℝ), f r := by
  let e := MeasurableEquiv.addRight (-1:ℝ)
  have n : e ⁻¹' Ioi (-1:ℝ) = Ioi 0 := by
    ext x
    change -1 < x + -1 ↔ 0 < x
    constructor <;> intro h <;> linarith
  have k : (volume : Measure ℝ).map e = volume := map_add_right_eq_self _ _
  rw [← show ((volume : Measure ℝ).restrict (Ioi 0)).map e = volume.restrict (Ioi (-1)) by
    rw [← n,← Measure.restrict_map e.measurable measurableSet_Ioi,k],
    lintegral_map_equiv]
  rfl

def zeroEvent (γ : Z →ₜ* GalQ) (U : Set GalQ) : Set Z :=
  γ ⁻¹' U ∩ Z.pos ⁻¹' {0}

theorem zero_meas (γ : Z →ₜ* GalQ) (m : MeasurableSet U) :
    MeasurableSet (zeroEvent γ U) :=
  (γ.continuous.measurable m).inter (Z.measurable_pos (measurableSet_singleton _))

theorem zero_avoids (γ : Z →ₜ* GalQ) (k : 1 ∉ U) :
    1 ∉ zeroEvent γ U := fun b => k (by simpa using (show γ 1 ∈ U from b.1))

omit [Fact (p : ℕ).Prime] in
theorem plain_arithmetic (inj : InjOn γ {z | Z.pos z = 0})
    (n : x.IsOver p) (B : x.Completion) : B.disc.Plain := by
  have := (Spot.cyclic n).discrete
  have : TotallyDisconnectedSpace (QuaternionForms.inertia x.D) :=
    ⟨isTotallyDisconnected_of_image (f := fun σ : QuaternionForms.inertia x.D => γ σ.val.val)
      (by fun_prop) (fun a b e => Subtype.ext (Subtype.ext (inj a.2 b.2 e)))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact B.disc.plain_of_profinite

theorem zero_plain (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v) (b : B.disc.Plain)
    (j : MeasurableSet U) (k : 1 ∉ U) :
    B.measure p (zeroEvent γ U) = ENNReal.ofReal (Real.log p) *
      ∫⁻ r in Ioi (-1:ℝ), prob (upperGroup p v r) U := by
  have := (Spot.cyclic n).discrete
  let f := γ.toMonoidHom.comp x.D.subtype
  have c : Continuous f := γ.continuous.comp continuous_subtype_val
  have d : f ⁻¹' U ⊆ {1}ᶜ := by
    intro z u e
    change z = 1 at e
    subst z
    exact k (by simpa using (show f 1 ∈ U from u))
  have l : (Subtype.val : x.D → Z) ⁻¹' zeroEvent γ U =
      f ⁻¹' U ∩ ↑(QuaternionForms.inertia x.D) := rfl
  rw [Place.Completion.measure,Measure.smul_apply,smul_eq_mul,Spot.vol,
    Measure.map_apply measurable_subtype_coe (zero_meas γ j),l,
    ← Measure.restrict_apply (c.measurable j),b.crossing_inertia,Measure.restrict_eq_self _ d,
    B.disc.descends_ram.spread_apply (c.measurable j),
    ← shift_breaks (fun r => prob (upperGroup p v r) U)]
  apply congrArg (ENNReal.ofReal (Real.log p) * ·)
  apply lintegral_congr
  intro s
  have u := intrinsic_upper a h n B m (s-1)
  rw [sub_add_cancel,geoRam,Subgroup.map_map] at u
  rw [← Measure.map_apply c.measurable j,map_prob (B.disc.descends_ram.compact s) f c,← u]

theorem zero_upper (a : φ.PresentsCover N α) (h : CoversGal N γ)
    (n : x.IsOver p) (B : x.Completion) (m : Carries γ x.D p v)
    (j : MeasurableSet U) (k : 1 ∉ U) :
    B.measure p (zeroEvent γ U) = ENNReal.ofReal (Real.log p) *
      ∫⁻ r in Ioi (-1:ℝ), prob (upperGroup p v r) U := by
  obtain ⟨T,K,_,δ,ψ,i,r,b,e,h'⟩ := quotient_presentation h a
  have t := towerAction a b r e
  obtain ⟨y,l,_⟩ := place_below b t x
  have o := (l.over t).mp n
  obtain ⟨_,_,_,A,d⟩ := presentation_data b h'
  let C := (A.nonempty_completion y).some
  obtain ⟨v',m',_⟩ := geometric_returns A d (cover_onto h') o
  have eq : v' = v := (place_transport (g := 1) t l
    (fun z => by rw [mul_one,one_mul]; rfl) m m').trans (one_smul _ _)
  subst v'
  have g := descend_off_one a b r e l C B p (zero_meas (Flow.snd GalQ) j)
    (zero_avoids (Flow.snd GalQ) k)
  exact g.symm.trans (zero_plain b h' o C m' (plain_arithmetic bijective_arithmetic.injOn o C) j k)

end ReturnComparison.Gaussian
