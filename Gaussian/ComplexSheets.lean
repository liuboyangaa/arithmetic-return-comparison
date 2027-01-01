import Gaussian.Signature

/-! Identify the real places directly on the very same coset sets
that carry the finite-prime tests. -/
noncomputable section
namespace ReturnComparison.Gaussian
open ShtukaTheory MeasureTheory Filter Topology Set
open GaussianFoundations GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun
open GaussianFoundations.Motives.Conductors QuaternionForms.Cone
open Complex
open scoped ENNReal

variable {a b : ℝ → ℂ} {d : ℝ} {Λ Ξ : ℂ → ℂ} {r r' : ℕ}

open GaussianFoundations.Statement GaussianFoundations.Zeros.Zeta
open ArithmeticFunction (vonMangoldt)
open NumberField

variable {Z : Flow} {γ : Z →ₜ* GalQ} {κ : Measure Z}
  {S : Zeros.Spectrum Z} {E : Zeros.Energy Z} {σ : Zeros.URep Z}
  {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {f : GalQ → ℂ}

open InfinitePlace
open scoped Classical ComplexConjugate
variable {ι : Qbar →+* ℂ} {v : AlgebraicPrime} {c : GalQ}

def ComplexAt (v : AlgebraicPrime) (c : GalQ) : Prop :=
  v.p = 0 ∧ ∃ ι : Qbar →+* ℂ, (∀ x, v.abs x = ‖ι x‖) ∧ ∀ x, ι (c x) = conj (ι x)

theorem complex_at (h : v.p = 0) : ∃ c, ComplexAt v c := by
  obtain ⟨ι,e⟩ := AlgebraicPrime.exists_complex h
  obtain ⟨c,t⟩ := exists_gal_comp ι (ComplexEmbedding.conjugate ι)
  exact ⟨c,h,ι,e,t⟩

theorem ComplexAt.square (h : ComplexAt v c) : c * c = 1 := by
  obtain ⟨_,ι,_,m⟩ := h
  apply AlgEquiv.ext
  intro x
  apply ι.injective
  change ι (c (c x)) = ι x
  rw [m,m,conj_conj]

theorem ComplexAt.nontrivial (h : ComplexAt v c) : c ≠ 1 := by
  obtain ⟨_,ι,_,m⟩ := h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) zero_lt_two
  intro k
  have u : conj (ι x) = ι x := (m x).symm.trans (by rw [k]; rfl)
  have a : ι x * conj (ι x) = -1 := by
    rw [u,← sq,← map_pow,hx,map_neg,map_one]
  rw [mul_conj] at a
  have b := congrArg Complex.re a
  simp only [ofReal_re,neg_re,one_re] at b
  exact (normSq_nonneg (ι x)).not_gt (b.trans_lt neg_one_lt_zero)

theorem complex_sheet (ι : Qbar →+* ℂ) (F : IntermediateField ℚ Qbar) [NumberField F] :
    ∃ e : Fibre F ≃ (F →+* ℂ), ∀ (g : GalQ) (x : F), e g x = ι (g x) := by
  let w (g : GalQ) := (ι.comp g.toAlgHom.toRingHom).comp (algebraMap F Qbar)
  have eq (a b : GalQ) : w a = w b ↔ (a : Fibre F) = b := by
    rw [QuotientGroup.eq]
    refine ⟨fun m x => a.symm_apply_eq.mpr (ι.injective (RingHom.congr_fun m x).symm),
      fun t => RingHom.ext fun x => congrArg ι (a.symm_apply_eq.mp (t x)).symm⟩
  let f := fun x : Fibre F => w x.out
  have i : Function.Injective f := fun x y m => by simpa using (eq _ _).mp m
  have : DiscreteTopology (Fibre F) := QuotientGroup.discreteTopology F.fixingSubgroup_isOpen
  let : Fintype (Fibre F) := Fintype.ofFinite _
  have n : Fintype.card (Fibre F) = Fintype.card (F →+* ℂ) := by
    rw [Embeddings.card, F.finrank_eq_fixingSubgroup_index,← Nat.card_eq_fintype_card]
    rfl
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨i,n⟩),
    fun g x => ?_⟩
  exact RingHom.congr_fun ((eq _ g).mpr (Quotient.out_eq _)) x

theorem complex_character (h : ComplexAt v c) (F : IntermediateField ℚ Qbar) [NumberField F] :
    fixedCount F.fixingSubgroup c = nrRealPlaces F := by
  obtain ⟨_,ι,_,m⟩ := h
  obtain ⟨e,he⟩ := complex_sheet ι F
  unfold fixedCount
  rw [← card_real_embeddings,← Nat.card_eq_fintype_card]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  rw [ComplexEmbedding.isReal_iff,← e.injective.eq_iff]
  have k : ComplexEmbedding.conjugate (e g) = e (c • (g : Fibre F)) := by
    apply RingHom.ext
    intro y
    change conj (e g y) = e (↑(c*g)) y
    rw [he,he]
    exact (m _).symm
  rw [k]

theorem complex_ambient (F : IntermediateField ℚ Qbar) [NumberField F] :
    fixedCount F.fixingSubgroup 1 = Module.finrank ℚ F := by
  rw [F.finrank_eq_fixingSubgroup_index]
  unfold fixedCount
  congr 1
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => one_smul _ _)

theorem complex_integrand [Riemann] (data : Setting E κ S γ) (h : ComplexAt v c)
    (H : Subgroup GalQ) (op : IsOpen (H : Set GalQ)) :
    ∃ (ρ : URep Z) (a : ℝ → ℂ), IsTerms κ ρ a ∧
      (∀ z, ρ.char z = (fixedCount H (γ z) : ℂ)) ∧
      ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)),
        a ξ = (archWeight ξ (fixedCount H 1) (fixedCount H c) : ℂ) := by
  obtain ⟨F,_,rfl⟩ := exists_fixed op
  rw [complex_ambient, complex_character h]
  exact signature_term data F

theorem ComplexAt.moves (h : ComplexAt v c) (g : GalQ) :
    ComplexAt (g • v) (g*c*g⁻¹) := by
  obtain ⟨p,ι,e,h⟩ := h
  refine ⟨p,ι.comp g.symm.toAlgHom.toRingHom,fun x => (AlgebraicPrime.smul_abs ..).trans
    (e _),fun x => ?_⟩
  change ι (g.symm (g (c (g.symm x)))) = conj (ι (g.symm x))
  rw [g.symm_apply_apply,h]

theorem ComplexAt.stabilizer (h : ComplexAt v c) (g : GalQ) :
    g • v = v ↔ g = 1 ∨ g = c := by
  obtain ⟨_,ι,e,m⟩ := h
  constructor
  · intro p
    have w : InfinitePlace.mk ι = InfinitePlace.mk (ι.comp g.toAlgHom.toRingHom) := by
      refine DFunLike.ext _ _ fun x => ?_
      change ‖ι x‖ = ‖ι (g x)‖
      rw [← e,← e,fixed_abs p]
    rcases InfinitePlace.mk_eq_iff.mp w with a | a
    · exact .inl (AlgEquiv.ext fun x => ι.injective (RingHom.congr_fun a x).symm)
    · exact .inr (AlgEquiv.ext fun x =>
        ι.injective ((RingHom.congr_fun a x).symm.trans (m x).symm))
  · rintro (rfl | rfl)
    · exact one_smul _ _
    refine AlgebraicPrime.ext (show (g • v).p = v.p from rfl) ?_
    refine AbsoluteValue.ext fun x => ?_
    rw [AlgebraicPrime.smul_abs,e,e,← norm_conj (ι (g.symm x)),← m,g.apply_symm_apply]

end ReturnComparison.Gaussian
