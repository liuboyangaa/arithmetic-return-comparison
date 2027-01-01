import Gaussian.FirstTest

/-! The dependence of the interval on the choice of an arithmetic
product cover over the same base. A unique simultaneous change of
coordinates relates the actual actions, with a strict composition law. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois
open GaussianFoundations.Motives.GaloisCurveConstruction
open GaussianFoundations.Motives (Onto TrueFrobenius)
open scoped Pointwise

variable {L : Lin} [World L] {Θ : Integers.Theta L}
  {M M' M'' : Cover Θ (.prod GalQ)} {a b : GalQ}

def Aligns (M M' : Cover Θ (.prod GalQ)) (a : GalQ) : Prop :=
  M.field = M'.field ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), M.field X →
    ∀ g : GalQ, M'.act (Flow.inr GalQ (a * g * a⁻¹)) X = M.act (Flow.inr GalQ g) X

theorem aligns_comp (p : Aligns M M' a) (q : Aligns M' M'' b) :
    Aligns M M'' (b * a) := by
  refine ⟨p.1.trans q.1,fun ι _ X m g => ?_⟩
  rw [show b * a * g * (b * a)⁻¹ = b * (a * g * a⁻¹) * b⁻¹ by group,
    q.2 ι X (p.1.le m), p.2 ι X m]

variable [Integers.Large L]

theorem layer_change (p : Aligns M M' a) (F : IntermediateField ℚ Qbar) :
    layer M' (F.map a.toAlgHom) = layer M F := by
  apply SubField.ext
  intro ι _ X
  rw [layer, layer, interval_iff, interval_iff, IsGalois.map_fixingSubgroup]
  constructor
  · rintro ⟨h,k⟩
    have m := p.1.ge h
    refine ⟨m,fun g r => ?_⟩
    rw [← p.2 ι X m]
    exact k _ ⟨g, r, rfl⟩
  · rintro ⟨h,k⟩
    refine ⟨p.1.le h,?_⟩
    rintro _ ⟨g,r,rfl⟩
    exact (p.2 ι X h g).trans (k g r)

variable [Sheaves L] [Places L]

theorem true_projection (t : TrueFrobenius M) : CoversGal M (Flow.snd GalQ) := by
  have r : Restricts M M (Onto.ofHom (.id _)) :=
    ⟨by simp +contextual, fun _ _ => rfl⟩
  have eq : (Flow.snd GalQ).comp (Onto.ofHom (Flow.Hom.id (.prod GalQ))).hom =
      Flow.snd GalQ := ContinuousMonoidHom.ext fun _ => rfl
  have p := over_true t r
  rw [eq] at p
  exact p

theorem unique_alignment (t : TrueFrobenius M) (s : TrueFrobenius M') :
    ∃! a, Aligns M M' a := by
  have eq := true_field_unique t s
  obtain ⟨r,h⟩ := exists_restricts M M' eq.ge
  obtain ⟨a,e,_⟩ := (cover_projection_iff (true_projection t)).mp (over_true s h)
  have ar (g) : r (Flow.inr GalQ g) = Flow.inr GalQ (a * g * a⁻¹) := by
    refine Flow.prod_ext ((r.pos_hom _).trans ((Flow.pos_inr _).trans
      (Flow.pos_inr _).symm)) ?_
    rw [Flow.snd_inr]
    exact eq_mul_inv_iff_mul_eq.mpr (e (Flow.inr GalQ g))
  refine ⟨a, ⟨eq, fun ι _ X m g => ?_⟩, fun b p => ?_⟩
  · rw [← ar, h.act (eq.le m)]
  have test (g) : b * g * b⁻¹ = a * g * a⁻¹ := by
    have c : Flow.inr GalQ (b * g * b⁻¹) = r (Flow.inr GalQ g) := by
      apply eq_of_act M' (by simp)
      intro ι _ X m
      exact (p.2 ι X (eq.ge m) g).trans (h.act m _).symm
    rw [ar] at c
    simpa using congrArg (Flow.snd GalQ) c
  exact simultaneous_unique (γ := MonoidHom.id GalQ) two_tests Function.surjective_id
    (δ := (MulAut.conj a).toMonoidHom) (fun g =>
      by change a * g * a⁻¹ * b = b * g; rw [← test, mul_assoc (b * g), inv_mul_cancel, mul_one])
    (fun g => by change a * g * a⁻¹ * a = a * g; group)

end ReturnComparison.Gaussian
