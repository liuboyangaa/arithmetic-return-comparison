import Comparison

/-! The entire system of sheets is compared before taking orbit sets.
Here X and Y may be arbitrary G-sets. In particular no normality is required. -/

set_option autoImplicit false
namespace ReturnComparison
open Set
noncomputable section

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
  {D B : Returns G} {i j : ℤ} {g f : G}

/-- Keep the actual label on each arrow. -/
def arrow (D : Returns G) (j : ℤ) (g : G) (x y : X) : Prop :=
  g ∈ slice D j ∧ g • x = y

def moves (D : Returns G) (j : ℤ) (x y : X) : Prop :=
  ∃ g, arrow D j g x y

theorem arrow_comp {x y z : X} (a : arrow D i f y z) (b : arrow D j g x y) :
    arrow D (i+j) (f*g) x z :=
  ⟨slice_mul a.1 b.1, by rw [mul_smul, b.2, a.2]⟩

theorem arrow_inverse {x y : X} (a : arrow D i f x y) : arrow D (-i) f⁻¹ y x :=
  ⟨slice_inv a.1, by rw [← a.2, inv_smul_smul]⟩

theorem arrow_natural (k : X → Y) (hk : ∀ g : G, ∀ x, k (g • x) = g • k x)
    {x y : X} (a : arrow D i f x y) : arrow D i f (k x) (k y) :=
  ⟨a.1, by rw [← hk, a.2]⟩

/-- On a fibre product the label has to agree, in addition to its degree. -/
theorem arrow_prod (x x' : X) (y y' : Y) :
    arrow D i g (x,y) (x',y') ↔ arrow D i g x x' ∧ arrow D i g y y' := by
  simp only [arrow, Prod.mk.injEq, Prod.smul_mk]
  tauto

theorem common_label (e : D = B) (i : ℤ) (x y : X) :
    {g : G | arrow D i g x y} = {g : G | arrow B i g x y} := by rw [e]

/-- Fixed points in the full family of (possibly non-normal) transitive tests. -/
theorem hits_iff_fixed (A : Set G) (U : Subgroup G) :
    Hits A U ↔ ∃ g ∈ A, ∃ x : G ⧸ U, g • x = x := by
  constructor
  · rintro ⟨a, ha, b, hb⟩
    refine ⟨a, ha, ↑b⁻¹, Eq.symm (QuotientGroup.eq.mpr ?_)⟩
    change (b⁻¹)⁻¹ * (a*b⁻¹) ∈ U
    rwa [inv_inv, ← mul_assoc]
  · rintro ⟨a, ha, z, hz⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨a, ha, b⁻¹, ?_⟩
    rw [inv_inv, mul_assoc]
    exact QuotientGroup.eq.mp (show (↑b : G ⧸ U) = ↑(a*b) from hz.symm)

theorem first_translate (hf : f ∈ slice D 1) (j : ℤ) (g : G) :
    g ∈ slice D j ↔ ∃ u ∈ inertia D, g = u * f^j := by
  constructor
  · intro h
    refine ⟨g * (f^j)⁻¹, ?_, by group⟩
    change _ ∈ slice D 0
    simpa using slice_mul h (slice_inv (first_zpow hf j))
  · rintro ⟨u, hu, rfl⟩
    simpa using slice_mul (show u ∈ slice D 0 from hu) (first_zpow hf j)

abbrev Branch (D : Returns G) (X : Type) [MulAction G X] :=
  Quotient (MulAction.orbitRel (inertia D) X)

def branch (D : Returns G) (x : X) : Branch D X := Quotient.mk _ x

theorem branch_eq (x y : X) :
    branch D x = branch D y ↔ ∃ u ∈ inertia D, u • y = x := by
  rw [branch, branch, Quotient.eq, MulAction.orbitRel_apply]
  exact ⟨fun ⟨u,h⟩ => ⟨_,u.property,h⟩, fun ⟨u,hu,h⟩ => ⟨⟨u,hu⟩,h⟩⟩

theorem moves_iff (hf : f ∈ slice D 1) (j : ℤ) (x y : X) :
    moves D j x y ↔ branch D y = branch D (f^j • x) := by
  rw [branch_eq]
  constructor
  · rintro ⟨g, hg, e⟩
    obtain ⟨u, hu, rfl⟩ := (first_translate hf j g).mp hg
    exact ⟨u, hu, by rw [← mul_smul, e]⟩
  · rintro ⟨u, hu, e⟩
    exact ⟨_, (first_translate hf j _).mpr ⟨u,hu,rfl⟩, by rw [mul_smul, e]⟩

theorem branch_respects (hf : f ∈ slice D i) {x y : X}
    (h : branch D x = branch D y) : branch D (f • x) = branch D (f • y) := by
  obtain ⟨u, hu, rfl⟩ := (branch_eq x y).mp h
  refine (branch_eq _ _).mpr ⟨f*u*f⁻¹, ?_, by rw [← mul_smul, ← mul_smul]; group⟩
  change _ ∈ slice D 0
  simpa using slice_mul (from_inertia hf hu) (slice_inv hf)

/-- The graded action on inertia orbits. -/
def step (hf : f ∈ slice D i) : Equiv.Perm (Branch D X) where
  toFun := Quotient.map (fun x => f • x) fun _ _ h =>
    Quotient.exact (branch_respects hf (Quotient.sound h))
  invFun := Quotient.map (fun x => f⁻¹ • x) fun _ _ h =>
    Quotient.exact (branch_respects (slice_inv hf) (Quotient.sound h))
  left_inv := by
    refine Quotient.ind ?_
    intro x
    change branch D (f⁻¹ • f • x) = branch D x
    rw [inv_smul_smul]
  right_inv := by
    refine Quotient.ind ?_
    intro x
    change branch D (f • f⁻¹ • x) = branch D x
    rw [smul_inv_smul]

theorem step_independent (hf : f ∈ slice D i) (hg : g ∈ slice D i) :
    step hf = (step hg : Equiv.Perm (Branch D X)) := by
  ext z
  induction z using Quotient.ind with
  | _ x =>
    change branch D (f • x) = branch D (g • x)
    refine (branch_eq _ _).mpr ⟨f*g⁻¹, ?_, by rw [← mul_smul, inv_mul_cancel_right]⟩
    change _ ∈ slice D 0
    simpa using slice_mul hf (slice_inv hg)

theorem step_mul (hf : f ∈ slice D i) (hg : g ∈ slice D j) :
    step (slice_mul hf hg) = (step hf * step hg : Equiv.Perm (Branch D X)) := by
  ext z
  induction z using Quotient.ind with
  | _ x =>
    change branch D ((f*g) • x) = branch D (f • g • x)
    rw [mul_smul]

def descend (D : Returns G) (k : X → Y) (hk : ∀ g : G, ∀ x, k (g • x) = g • k x) :
    Branch D X → Branch D Y :=
  Quotient.map k fun x y h => by
    obtain ⟨u, hu, rfl⟩ := (branch_eq (D := D) x y).mp (Quotient.sound h)
    exact Quotient.exact ((branch_eq _ _).mpr ⟨u, hu, (hk u y).symm⟩)

theorem step_natural (hf : f ∈ slice D i)
    (k : X → Y) (hk : ∀ g : G, ∀ x, k (g • x) = g • k x) (z : Branch D X) :
    descend D k hk (step hf z) = step hf (descend D k hk z) := by
  induction z using Quotient.ind with
  | _ x => exact congrArg (branch D) (hk f x)

theorem hit_iff_return (hf : f ∈ slice D 1) (j : ℤ) (U : Subgroup G) :
    Hits (slice D j) U ↔ ∃ z : Branch D (G ⧸ U), step (first_zpow hf j) z = z := by
  rw [hits_iff_fixed]
  constructor
  · rintro ⟨g, hg, x, hx⟩
    exact ⟨branch D x, ((moves_iff hf j x x).mp ⟨g, hg, hx⟩).symm⟩
  · rintro ⟨z, hz⟩
    induction z using Quotient.ind with
    | _ x =>
      obtain ⟨g,hg,e⟩ := (moves_iff hf j x x).mpr hz.symm
      exact ⟨g,hg,x,e⟩

end
end ReturnComparison
