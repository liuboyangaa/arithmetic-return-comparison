import Gaussian.ArchDensities

/-! Time reversal on the original completion measure. The Newton
kernel contributes the Jacobian; Haar measure itself is invariant. -/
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


open QuaternionForms.Spin
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G]

theorem push_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) {f : A → B} {d : B → ℝ≥0∞} (m : Measurable f) (n : Measurable d) :
    (ν.map f).withDensity d = (ν.withDensity (d ∘ f)).map f := by
  ext W w
  rw [withDensity_apply _ w, Measure.restrict_map m w, lintegral_map n m,
    Measure.map_apply m w, withDensity_apply _ (m w)]
  rfl

theorem invert_newton (Y : Shape G) (x : G) :
    Y.density 1 1 x⁻¹ = ENNReal.ofReal (Real.exp (-pos x)) * Y.density 1 1 x := by
  rw [Y.density_eq,Y.density_eq,pos_inv,neg_neg,Y.newton_rot_inv]
  have e : (Real.exp (pos x / 2) ^ 2)⁻¹ = Real.exp (-pos x) := by
    rw [Real.exp_neg,sq,← Real.exp_add,add_halves]
  rw [← e, ← newton_smul _ _ _ (Real.exp_pos _).ne', ← smul_mul_assoc,
    smul_smul,← Real.exp_add,← add_div,add_neg_cancel,zero_div,Real.exp_zero,one_smul]

def reverseWeight (u : ℝ) := ENNReal.ofReal (Real.exp (-u))

theorem reverse_shape (Y : Shape G) :
    (Y.measure 1 1).map Inv.inv =
      (Y.measure 1 1).withDensity (reverseWeight ∘ pos) := by
  let d := Y.density 1 1
  have e : Measurable (d ∘ Inv.inv) := (Y.measurable_density _ _).comp measurable_inv
  have w : Measurable (reverseWeight ∘ (pos : G → ℝ)) :=
    (show Measurable reverseWeight by unfold reverseWeight; fun_prop).comp QuaternionForms.measurable_pos
  have a := push_density (haar G) measurable_inv e
  rw [Measure.map_inv_eq_self,show (d ∘ Inv.inv) ∘ Inv.inv = d by ext x; simp] at a
  unfold Shape.measure
  rw [← a, ← withDensity_mul _ (Y.measurable_density 1 1) w]
  congr 1
  ext x
  exact (invert_newton Y x).trans (mul_comm _ _)

def Reverses (ν : Measure G) : Prop :=
  (ν.map Inv.inv).restrict (pos ⁻¹' Ioi 0) =
    (ν.restrict (pos ⁻¹' Ioi 0)).withDensity (reverseWeight ∘ pos)

theorem reverses_off {ν ρ : Measure G}
    (h : ν.restrict {σ | pos σ ≠ 0} = ρ.restrict {σ | pos σ ≠ 0})
    (e : ρ.map Inv.inv = ρ.withDensity (reverseWeight ∘ pos)) :
    Reverses ν := by
  have m : MeasurableSet ((pos : G → ℝ) ⁻¹' Ioi 0) := QuaternionForms.measurable_pos measurableSet_Ioi
  have a := Measure.restrict_congr_mono (show (pos : G → ℝ) ⁻¹' Ioi 0 ⊆ {σ | pos σ ≠ 0}
    from fun _ x => x.out.ne') h
  have b := Measure.restrict_congr_mono
    (show Inv.inv ⁻¹' ((pos : G → ℝ) ⁻¹' Ioi 0) ⊆ {σ | pos σ ≠ 0} from by
      intro x u
      change 0 < pos x⁻¹ at u
      rw [pos_inv,neg_pos] at u
      exact u.ne) h
  rw [Reverses,a, Measure.restrict_map measurable_inv m,b,
    ← Measure.restrict_map measurable_inv m,e, restrict_withDensity m]

theorem reverses_map {G' : Type} [Group G'] [TopologicalSpace G'] [MeasurableSpace G']
    [Scaled G'] {ν : Measure G} (b : Reverses ν) (f : G → G') (m : Measurable f)
    (p : ∀ x, pos (f x) = pos x) (i : ∀ x, f x⁻¹ = (f x)⁻¹) :
    Reverses (ν.map f) := by
  have a : (ν.map f).map Inv.inv = (ν.map Inv.inv).map f := by
    rw [Measure.map_map measurable_inv m,Measure.map_map m measurable_inv,
      show Inv.inv ∘ f = f ∘ Inv.inv from funext fun x => (i x).symm]
  have q : f ⁻¹' (pos ⁻¹' Ioi 0) = pos ⁻¹' Ioi 0 := by ext; simp [p]
  have r : (reverseWeight ∘ pos) ∘ f = reverseWeight ∘ pos := by ext; simp [p]
  have n : MeasurableSet ((pos : G' → ℝ) ⁻¹' Ioi 0) :=
    QuaternionForms.measurable_pos measurableSet_Ioi
  rw [Reverses,a,Measure.restrict_map m n,Measure.restrict_map m n,q,
    show (ν.map Inv.inv).restrict (pos ⁻¹' Ioi 0) = _ from b,push_density _ m
    ((show Measurable reverseWeight by unfold reverseWeight; fun_prop).comp
      QuaternionForms.measurable_pos),r]

theorem completion_reverses (A : Cone.Arithmetic α κ) (C : o.Completion) (v : Spot) :
    Reverses (C.measure v) := by
  have := A.closed
  obtain ⟨Y,y,_⟩ := C.disc.exists_obeys
  have h := reverses_map (reverses_off y.crossing (reverse_shape Y))
    (Subtype.val : o.D → Z) measurable_subtype_coe (fun _ => rfl) (fun _ => rfl)
  unfold Reverses Place.Completion.measure
  rw [Measure.map_smul _ measurable_inv.aemeasurable,Measure.restrict_smul,Measure.restrict_smul,
    withDensity_smul_measure]
  exact congrArg (fun ν : Measure Z => ENNReal.ofReal v.vol • ν) h

end ReturnComparison.Gaussian
