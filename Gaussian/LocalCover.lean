import Gaussian.PeriodMap

/-! Descent over an arbitrary intermediate flow. The construction is
inspired by Extension.Above.exists_covers (Cone/Compositum) for a map
to the line. Here the period morphism must be prescribed, and its
entire kernel acts on the relative local field. -/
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

theorem local_cover (t : TowerAction α β q i) (h : LiesOver i x y)
    (A : y.Completion) (B : x.Completion) : HasLocalCover i A B (periodMap t h) := by
  let π := periodMap t h
  have := restriction_kernel_compact q
  have inj : (α.action q.hom.toMonoidHom.ker).Faithful := by
    intro g a
    exact Subtype.ext (inv_eq_one.mp (α.faithful _ a))
  obtain ⟨c,f,r,base,move⟩ := valued_extension t h A B
  obtain ⟨P,_,e,u,j,H,ρ,l,k,closed,w,z,_⟩ :=
    t.galois.exists_compositum inj B.ι f (fun a => ⟨A.ι a,base a⟩)
  have : CompactSpace H := isCompact_iff_compactSpace.mp closed.isCompact
  let _ := w.vField
  have left (a) : j (e a) = B.ι a := DFunLike.congr_fun l a
  have right (a) : j (u a) = f a := DFunLike.congr_fun k a
  have scale : Scales c j := by
    refine ⟨r.pos,?_⟩
    have eq := w.mul_v_eq j (.id P) r.pos one_pos
      (by simpa only [right] using r.v_map) (fun a => (w.vHom.v_map a).trans (by simp))
    simpa using eq
  have ground (a) : e (i a) = u (A.ι a) :=
    j.injective ((left _).trans ((right _).trans (base a)).symm)
  have spans (R : ConstSubfield P) (ku : ∀ a, u a ∈ R) (ke : ∀ b, e b ∈ R) :
      ∀ a, a ∈ R := by
    intro a
    apply w.mem_of_fixing R.isOpSubfield ku
    intro g fixed
    have id : g = 1 := Subtype.ext (inj _ fun b =>
      e.injective ((z g b).symm.trans (fixed _ (ke b))))
    rw [id,ρ.one_apply]
  have onConsts {p : P → Prop} (m : ∀ a, p (u a)) {a} (n : a ∈ consts P) : p a := by
    obtain ⟨b,_,rfl⟩ := n
    exact m b
  have stable (σ : x.D) (a : P) : B.S σ (j a) ∈ range j := by
    let R := ConstSubfield.ofRange j (fun d n => by
      obtain ⟨b,_,s⟩ := B.mem_consts.mp n
      exact ⟨e b,(left _).trans s⟩)
    have fixed (b) : B.S σ (j (u b)) ∈ R :=
      ⟨u (A.S (π σ) b),(right _).trans (by rw [right,move])⟩
    exact spans (R.preimage ((B.S σ).comp j) (fun _ n => onConsts (p := fun d => B.S σ (j d) ∈ R) fixed n))
      fixed (fun b => ⟨e (α σ b), (left _).trans (show B.ι (α σ b) = B.S σ (j (e b)) by rw [left,B.equivariant])⟩) a

  have realize (g : H) : ∃ σ : x.D, ∀ b, B.S σ (j b) = j (ρ g b) := by
    have m : g.val.val⁻¹ ∈ x.D := by
      apply geometric_stabilizer.mpr
      apply Place.ext_finite
      refine CSubring.ext fun a => ?_
      rw [Place.mem_smul,← B.finite,← B.finite,← left,← left,
        scale.v_nonneg_iff,scale.v_nonneg_iff,← w.v_apply (φ := w.vHom) g (e a),z]
      rfl
    let σ : x.D := ⟨_,m⟩
    have kernel : π σ = 1 := Subtype.ext g.val⁻¹.2
    have ok (a) : B.S σ (j (u a)) = j (ρ g (u a)) := by
      rw [w.fixes,right,move]
      change f (A.S (π σ) _) = _
      rw [kernel,A.S.one_apply]
    refine ⟨σ,spans (.equalizer ((B.S σ).comp j) (j.comp (ρ g))
      (fun _ n => onConsts (p := fun d => B.S σ (j d) = j (ρ g d)) ok n)) ok ?_⟩
    intro b
    change B.S σ (j (e b)) = j (ρ g (e b))
    rw [left,B.equivariant,z,left]
    rfl
  obtain ⟨S,wS⟩ := B.S.exists_rescale (Rescale.scales B.F (inv_pos.mpr r.pos))
    Rescale.surjective_of (by simp)
  have dense : scale.toRescale.Dense := by
    refine Rescale.surjective_of.forall.mpr (fun b d => ?_)
    obtain ⟨a,bd⟩ := B.dense b (d / c⁻¹)
    exact ⟨e a, by rwa [Scales.toRescale_apply,← map_sub,
      (Rescale.scales B.F (inv_pos.mpr r.pos)).le_v_iff,left]⟩
  obtain ⟨T,covers,act⟩ := Scaling.exists_covers_of_dense (φ := w.vHom) (π := π)
    (S := A.S) S w (fun _ => Iff.rfl) dense (period_onto t h)
    (fun σ a => (wS ..).trans (congrArg _ (show B.S σ (j (u a)) = j (u _) by
      rw [right,right,move])))
    (fun σ a => by
      obtain ⟨b,e⟩ := stable σ a
      exact ⟨b,(congrArg (Rescale.of c⁻¹) e).trans (wS _ _).symm⟩)
    (fun g => by
      obtain ⟨σ,rσ⟩ := realize g
      exact ⟨σ,fun a => (wS ..).trans (congrArg _ (rσ a))⟩)
    (period_small π)
  exact ⟨P,_,T,_,e,j,c,covers,scale,left,ground,fun σ b =>
    (Rescale.of c⁻¹).injective ((wS σ (j b)).symm.trans (act σ b))⟩

end ReturnComparison.Gaussian
