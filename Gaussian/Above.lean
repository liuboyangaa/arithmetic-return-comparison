import Gaussian.TowerAction

/-! The comparison of places is the actual restriction of valuation
rings. It applies before either cover has a Galois marking. -/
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

def LiesOver (i : K →ₒ L) (x : α.Place) (y : β.Place) : Prop :=
  ∀ a, i a ∈ x.z.finite ↔ a ∈ y.z.finite

theorem LiesOver.unique {y' : β.Place} (h : LiesOver i x y) (k : LiesOver i x y') :
    y = y' := Place.ext_finite (CSubring.ext fun a => (h a).symm.trans (k a))

theorem LiesOver.finite (h : LiesOver i x y) (t : TowerAction α β q i) :
    (t.down x.z).finite = y.z.finite := by
  refine CSubring.ext fun b => ?_
  simpa only [TowerAction.down,Special.mem_comp] using h b

theorem LiesOver.periods (h : LiesOver i x y) (t : TowerAction α β q i) :
    x.D.map q.hom.toMonoidHom = y.D :=
  (t.periods x.z).trans (periods_congr (h.finite t))

theorem LiesOver.over (h : LiesOver i x y) (t : TowerAction α β q i) :
    x.IsOver spot ↔ y.IsOver spot := by
  have e : range (pos : x.D → ℝ) = range (pos : y.D → ℝ) := by
    apply Subset.antisymm
    · refine range_subset_iff.mpr fun z =>
        ⟨⟨q z,(h.periods t).le ⟨z,z.2,rfl⟩⟩,q.pos_hom z⟩
    · intro u m
      obtain ⟨a,rfl⟩ := m
      obtain ⟨z,b,w⟩ := (h.periods t).ge a.2
      exact ⟨⟨z,b⟩,(q.pos_hom z).symm.trans (congrArg Y.pos w)⟩
  exact Eq.congr_left e

theorem LiesOver.smul (h : LiesOver i x y) (t : TowerAction α β q i) (z : Z) :
    LiesOver i (z • x) (q z • y) := by
  intro a
  rw [Place.mem_smul,t.act,Place.mem_smul]
  exact h _

theorem place_below (b : ψ.PresentsCover M β) (t : TowerAction α β q i) (x : α.Place) :
    ∃! y : β.Place, LiesOver i x y := by
  obtain ⟨_,_,_,_,_,⟨G⟩⟩ := b.globalCurve
  have := b.algClosed M.act.constants_le
  have nz : β.periods (t.down x.z) ≠ ⊥ := by
    obtain ⟨u,m,p⟩ := Cocompact.exists_pos (D := x.D)
    intro e
    have k : q u = 1 := ((t.periods x.z).trans e).le ⟨u,m,rfl⟩
    exact p.ne' (by rw [← q.pos_hom,k]; simp)
  obtain ⟨y,e⟩ := G.exists_place nz
  have eq : (t.down x.z).finite = y.z.finite :=
    (congrArg Special.finite e.symm).trans (Special.finite_map ..)
  have l : LiesOver i x y := by
    intro c
    simpa only [TowerAction.down,Special.mem_comp] using (SetLike.ext_iff.mp eq c)
  exact ⟨y,l,fun _ m => m.unique l⟩

theorem place_above (a : φ.PresentsCover N α) (t : TowerAction α β q i) (y : β.Place) :
    ∃ x : α.Place, LiesOver i x y := by
  have := restriction_kernel_compact q
  obtain ⟨_,_,_,w,e⟩ := t.galois.exists_special (Subring.ext t.constants) y.z
  have ring : (t.down w).finite = y.z.finite := by
    refine CSubring.ext fun b => ?_
    simpa only [TowerAction.down,Special.mem_comp] using (e b).1
  have eq : (α.periods w).map q.hom.toMonoidHom = y.D :=
    (t.periods w).trans (periods_congr ring)
  have nz : α.periods w ≠ ⊥ := by
    obtain ⟨u,m,p⟩ := Cocompact.exists_pos (D := y.D)
    obtain ⟨b,f,k⟩ := eq.ge m
    intro l
    have r : b = 1 := l.le f
    exact p.ne' (by rw [← k,r,map_one]; simp)
  obtain ⟨_,_,_,_,_,⟨G⟩⟩ := a.globalCurve
  have := a.algClosed N.act.constants_le
  obtain ⟨x,m⟩ := G.exists_place nz
  have d : x.z.finite = w.finite := (Special.finite_map ..).symm.trans
    (congrArg Special.finite m)
  exact ⟨x,fun b => by rw [d]; exact (e b).1⟩

theorem same_fibre (t : TowerAction α β q i) {x' : α.Place}
    (h : LiesOver i x y) (k : LiesOver i x' y) :
    ∃ z : Z, q z = 1 ∧ z • x = x' := by
  have sur (c : Const L) : ∃ a, t.down x.z a = c := by
    obtain ⟨a,_,e⟩ := (t.constants (c : L)).mp c.2
    exact ⟨a,by rw [t.down_apply,e,x.const]⟩
  have eq := (k.finite t).trans (h.finite t).symm
  obtain ⟨j,m⟩ := (t.down x.z).exists_map_of_type_eq sur
    ((Special.type_eq_iff_finite_eq _).mpr eq)
  have fix (c : Const L) : j c = c := by
    obtain ⟨a,_,e⟩ := (t.constants (c : L)).mp c.2
    have l := congrArg (fun b => b a) m
    simpa [t.down_apply,e] using l
  obtain ⟨z,e,u⟩ := t.lift_equality x.z x'.z 1 (by
    intro a
    have l := congrArg (fun b => b a) m
    change x'.z _ = x.z (i (β (q.hom 1) a))
    simpa [t.down_apply,fix] using l.symm)
  exact ⟨z,e.trans (map_one q.hom),Place.ext fun a =>
    (Place.smul_apply ..).trans (u a).symm⟩

end ReturnComparison.Gaussian
