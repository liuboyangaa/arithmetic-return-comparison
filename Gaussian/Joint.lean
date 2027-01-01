import Gaussian.Sheets

/-! One return acts simultaneously on any family of intermediate fields
and embeddings. The same element must work on every member, even when
the index set is infinite. This applies to the actual geometric action,
not just to an abstract coset model. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory
open GaussianFoundations GaussianFoundations.Integers
open GaussianFoundations.Motives.GaloisCurveConstruction

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L}
  {Z : Flow} {N : Cover Θ Z} {γ : Z →ₜ* GalQ} {M : Cover Θ (.prod GalQ)}
  {D : Lin} [World D] [Sheaves D] [Places D] {c : GaussianFoundations.Curve D Z}
  {x : D.Place} {p : ℕ} {v : AlgebraicPrime}

/-- Relation defined by actual motion of the Gaussian sheets. -/
def OrbitTest (N : Cover Θ Z) (M : Cover Θ (.prod GalQ)) (c : GaussianFoundations.Curve D Z)
    (x : D.Place) (p : ℕ) (n : ℤ) {I : Type} (F : I → IntermediateField ℚ Qbar)
    (A B : ∀ i, Sheet M (F i)) : Prop :=
  ∃ z ∈ c.stab x, Z.pos z = (n : ℝ) * Real.log p ∧ ∀ i, ActsOn N z (A i) (B i)

def Compares (N : Cover Θ Z) (M : Cover Θ (.prod GalQ)) (c : GaussianFoundations.Curve D Z)
    (x : D.Place) (p : ℕ) (v : AlgebraicPrime) : Prop :=
  ∀ (n : ℤ) {I : Type} (F : I → IntermediateField ℚ Qbar)
    (f g : ∀ i, F i →ₐ[ℚ] Qbar),
    OrbitTest N M c x p n F (fun i => sheetEquiv M (F i) (f i))
      (fun i => sheetEquiv M (F i) (g i)) ↔
    ∃ a : GalQ, v.IsInertia ((v.frob ^ n)⁻¹ * a) ∧
      ∀ i, g i = a.toAlgHom.comp (f i)

variable {k : CoversGal N γ}

theorem joint_of_at (r : Restricts N M (coverQuotient k)) (hp : v.p.Prime)
    (e : atPlace γ c x p = localGroup v hp) : Compares N M c x p v := by
  intro n I F f g
  constructor
  · rintro ⟨z,m,t,b⟩
    refine ⟨γ z, (mem_local hp).mp ?_, fun i => (sheet_action_iff r z _ _).mp (b i)⟩
    rw [← e,read_place]
    exact ⟨z,m,t,rfl⟩
  · rintro ⟨a,u,b⟩
    have test := (mem_local hp).mpr u
    rw [← e,read_place] at test
    obtain ⟨z,m,t,rfl⟩ := test
    exact ⟨z,m,t,fun i => (sheet_action_iff r z _ _).mpr (b i)⟩

theorem joint_orbits (r : Restricts N M (coverQuotient k)) (h : Realizes γ c x p v) :
    Compares N M c x p v := by
  obtain ⟨_,hp,e,_⟩ := h
  exact joint_of_at r hp e

theorem orbits_on_cover [Sheaves L] [Places L] (R : Realisation N D)
    (k : CoversGal N γ) :
    ∃ M : Cover Θ (.prod GalQ), Motives.TrueFrobenius M ∧
      Restricts N M (coverQuotient k) ∧ ∀ p : Nat.Primes, ∀ᵐ x ∂curveLaw R.curve p,
        ∃! v : AlgebraicPrime, Realizes γ R.curve x p v ∧ Compares N M R.curve x p v := by
  obtain ⟨M, r, t⟩ := true_cover k
  refine ⟨M,t,r,fun p => ?_⟩
  filter_upwards [gaussian_return (matches_of_cover R k) p] with x ex
  obtain ⟨v, h, only⟩ := ex
  exact ⟨v,⟨h,joint_orbits r h⟩,fun _ w => only _ w.1⟩

end ReturnComparison.Gaussian
