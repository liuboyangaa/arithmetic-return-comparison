import Gaussian.GermChange

/-! Change of base for whole (possibly infinite) local coverings. -/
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


theorem transfer_cover (c : GermChange C B) (M : C.S.Covering) :
    ∃ N : B.S.Covering, ∃ (d : ScaledHom N.G M.G) (_ : Bijective d)
      (j : M.L →ₒ N.L), Surjective j ∧
      (∀ a, N.φ a = j (M.φ (c.y a))) ∧
      (∀ s a, N.T s (j a) = j (M.T (d s) a)) ∧
      ∃ φ, N.T.hat.NearQuot M.T.hat φ d := by
  let f := Rescale.of c.t⁻¹ (E := M.L)
  have sc : Scales c.t⁻¹ f := Rescale.scales _ (inv_pos.2 c.sc.pos)
  have full : Surjective f := Rescale.surjective_of
  have mem (a) : f a ∈ consts _ ↔ a ∈ consts M.L := Rescale.of_mem_consts
  obtain ⟨S,e⟩ := M.T.exists_rescale sc full mem
  let ρ := c.δ.comp M.π
  have ker (s : M.G) : ρ s = 1 ↔ M.π s = 1 := by
    change c.δ (M.π s) = 1 ↔ _
    exact ⟨fun h => Subtype.ext ((c.d _).symm.trans (congrArg Subtype.val h)),
      fun h => by rw [h,map_one]⟩
  let j : B.F →ᵥ Rescale M.L c.t⁻¹ :=
    (show Scales c.t (M.φ.toOpHom.comp c.y) by simpa using M.φ.scales.comp c.sc).toRescale
  have k (a) : j a = f (M.φ (c.y a)) := rfl
  have cv : S.Covers B.S j ρ := by
    refine ⟨fun σ a => ?_,c.onto.comp M.covers.surjective,fun {a} => ?_,
      fun a => ?_,fun {a} h => ?_,fun {V} n => ?_⟩
    · rw [k,k,e,M.covers.apply_map,c.commute]
      rfl
    · obtain ⟨a,rfl⟩ := full a
      rw [mem,M.covers.mem_consts]
      constructor
      · rintro ⟨b,l,rfl⟩
        obtain ⟨x,rfl⟩ := c.full b
        exact ⟨x,(c.mem x).mp l,k x⟩
      · rintro ⟨x,l,h⟩
        rw [k] at h
        exact ⟨_,(c.mem x).mpr l,f.injective h⟩
    · obtain ⟨a,rfl⟩ := full a
      let g : ρ.gal → M.π.gal := fun x => ⟨x.val,(ker _).1 x.property⟩
      have cg : Continuous g := continuous_subtype_val.subtype_mk _
      simp only [e]
      exact f.continuous.comp ((M.covers.continuous a).comp cg)
    · obtain ⟨a,rfl⟩ := full a
      obtain ⟨x,rfl⟩ := M.covers.fixed (a := a) fun g m =>
        f.injective ((e _ _).symm.trans (h g ((ker _).2 m)))
      obtain ⟨b,rfl⟩ := c.full x
      exact ⟨b,k b⟩
    · let g : ρ.gal → M.π.gal := fun x => ⟨x.val,(ker _).1 x.property⟩
      have cg : Continuous g := continuous_subtype_val.subtype_mk _
      exact (cg.tendsto 1).eventually (M.covers.small n)
  exact ⟨⟨_,_,S,j,ρ,cv⟩,.id _,bijective_id,f,full,k,e,hat_near sc full
    (fun a => (mem a).mpr) e⟩

end ClosureComparison
end ReturnComparison.Gaussian
