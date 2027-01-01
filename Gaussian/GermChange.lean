import Gaussian.HatScale

/-! Translate the representative of an orbit and change the completion.
The valuation scale is recovered, not assumed to be one. -/
noncomputable section
namespace ReturnComparison.Gaussian
open QuaternionForms QuaternionForms.Translations
open GaussianFoundations GaussianFoundations.Laurent Function Topology Set
namespace ClosureComparison
variable {K L J G H : Type} [CField K] [CField L] [CField J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {α : Translations K Flow.line} {β : Translations L (Flow.line × G)}
  {δ : Translations J (Flow.line × H)} {i : K →ₒ L} {j : K →ₒ J}
  {f : L →ₒ J}
  {q : (Flow.line × H) ≃ₜ* (Flow.line × G)}
  {o : α.Place} {C : o.Completion} {T : Largest C}
  {o' : α.Place} {B : o'.Completion} {P : Largest B}
open GaussianFoundations.Lie QuaternionForms.Spin


structure GermChange (C : o.Completion) (B : o'.Completion) where
  σ : Flow.line
  δ : ScaledHom o.D o'.D
  d : ∀ x, (δ x).val = x.val
  onto : Surjective δ
  t : ℝ
  y : B.F →ₒ C.F
  sc : Scales t y
  full : Surjective y
  mem : ∀ a, y a ∈ consts C.F ↔ a ∈ consts B.F
  base : ∀ a, y (B.ι a) = C.ι (α σ a)
  commute : ∀ x a, C.S x (y a) = y (B.S (δ x) a)

theorem germ_shift {σ : Flow.line} (q : σ • o = o') (C : o.Completion) (B : o'.Completion) :
    ∃ (t : ℝ) (y : B.F →ₒ C.F), Scales t y ∧ ∀ a, y (B.ι a) = C.ι (α σ a) :=
  B.toGerm.exists_scales (C.ι.comp (α σ)) fun a =>
    C.finite.trans (by rw [← q];exact Place.mem_smul.symm)

theorem germ_change {σ : Flow.line} (q : σ • o = o') (C : o.Completion) (B : o'.Completion) :
    Nonempty (GermChange C B) := by
  have comm (x : Flow.line) : σ⁻¹ * x * σ = x := by
    rw [show σ⁻¹ * x = x * σ⁻¹ from (show ∀ a b : Multiplicative ℝ, a * b = b * a from mul_comm) _ _,
      mul_assoc,inv_mul_cancel,mul_one]
  have m (x : Flow.line) : x ∈ o'.D ↔ x ∈ o.D := by rw [← q,Place.mem_D_smul,comm]
  let δ : ScaledHom o.D o'.D :=
    ⟨⟨.mk' (fun x => ⟨x.val,(m _).2 x.property⟩) (fun _ _ => rfl),
      continuous_subtype_val.subtype_mk _⟩,fun _ => rfl⟩
  obtain ⟨t,y,sc,base⟩ := germ_shift q C B
  obtain ⟨r,z,p,b⟩ := germ_shift (show σ⁻¹ • o' = o by rw [← q,inv_smul_smul]) B C
  have u : y.comp z = OpHom.id C.F := by
    apply ValuedFieldHom.Dense.ext (E := C.toGerm.isValuation_comp.Field)
      (φ := ⟨C.ι,fun _ => rfl⟩) C.dense (sc.comp p) Scales.id
    refine fun a : K => ?_
    change y (z (C.ι a)) = C.ι a
    rw [b,base,← α.mul_apply,inv_mul_cancel,α.one_apply]
  refine ⟨σ,δ,fun _ => rfl,fun x => ⟨⟨x.val,(m _).1 x.property⟩,rfl⟩,t,y,sc,
    fun a => ⟨z a,congr($u a)⟩,fun a => ?_,base,fun x a => ?_⟩
  · constructor
    · intro k
      obtain ⟨c,l,h⟩ := C.mem_consts.mp k
      exact B.mem_consts.mpr ⟨c,l,y.injective (by rw [base,α.const σ l,h])⟩
    · intro k
      obtain ⟨c,l,rfl⟩ := B.mem_consts.mp k
      exact C.mem_consts.mpr ⟨c,l,by rw [base,α.const σ l]⟩
  · apply DFunLike.congr_fun (ValuedFieldHom.Dense.ext (E := B.toGerm.isValuation_comp.Field)
      (φ := ⟨B.ι,fun _ => rfl⟩) B.dense ((Covering.scales C.S x).comp sc)
      (sc.comp (Covering.scales B.S (δ x))) _) a
    refine fun c : K => ?_
    change C.S x (y (B.ι c)) = y (B.S (δ x) (B.ι c))
    rw [base,C.equivariant,B.equivariant,base,← α.mul_apply,← α.mul_apply]
    exact congrArg (fun u => C.ι (α u c))
      ((show ∀ a b : Multiplicative ℝ, a * b = b * a from mul_comm) _ _)

end ClosureComparison
end ReturnComparison.Gaussian
