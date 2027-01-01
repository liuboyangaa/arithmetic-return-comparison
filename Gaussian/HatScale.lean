import Gaussian.NoSign

/-! An equivariant change of valuation scale on a local field induces a
near quotient on the completed objects used to measure rotations.
This step includes the extension of constants in Hat. -/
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
  {P : Largest C}
open GaussianFoundations.Lie QuaternionForms.Spin


theorem hat_near {F E D : Type} [VField F] [VField E] [Group D] [TopologicalSpace D]
    [MeasurableSpace D] [Scaled D] {S : Scaling F D} {S' : Scaling E D}
    {i : F →ₒ E} {t : ℝ} (h : Scales t i) (u : Surjective i)
    (k : ∀ a ∈ consts F, i a ∈ consts E) (e : ∀ σ a, S' σ (i a) = i (S σ a)) :
    ∃ φ, S'.hat.NearQuot S.hat φ (ScaledHom.id D) := by
  obtain ⟨j,p,hj⟩ := Hat.exists_map h k
  have base a : j (Hat.of F a) = Hat.of E (i a) := Hat.incl_inj.1 (by simp [hj])
  have c : ∀ a ∈ consts (Hat F), j a ∈ consts (Hat E) :=
    Hat.forall_consts.2 fun b => Hat.incl_mem_consts.1 (by
      rw [hj, Hat.extend_seq]
      exact Ultra.ultralimit_mem_consts fun n => k _ (b n).mem)
  have l (σ : D) (a : Hat F) : S'.hat σ (j a) = j (S.hat σ a) :=
    DFunLike.congr_fun (Hat.ext ((Covering.scales S'.hat σ).comp p)
      (p.comp (Covering.scales S.hat σ))
      (fun x => by simp only [OpHom.comp_apply,S.hat.const σ (Const.mem _),
        S'.hat.const σ (c _ (Const.mem _))])
      (fun x => by simp [base,e])) a
  refine ⟨p.int,⟨by simpa using p.pos, by simp,fun a => c _ a.mem,
    surjective_id,fun σ a => 𝒪.ext (l σ a.val)⟩,fun B a m cl _ => ?_⟩
  apply (Hat.spans E).mem (.id _) (fun _ => B.const_mem) _ cl a.val
  apply Covering.mem_of_int
  intro x
  obtain ⟨b,hb⟩ := u x.val
  have m' : 0 ≤ v b := h.v_nonneg_iff.mp (hb.symm ▸ x.v_nonneg)
  have g : j (Hat.of F b) ∈ B := m (.mk (Hat.of F b) (by simpa using m'))
  rwa [base,hb] at g

end ClosureComparison
end ReturnComparison.Gaussian
