import Gaussian.NativeAuxiliary
import Gaussian.Subdirect

/-! Read separation on the actual Weil kernel, without identifying
splittings of two different models. -/
noncomputable section
namespace ReturnComparison.Gaussian
namespace WeilDescent.Native
open GaussianFoundations GaussianFoundations.Ideles
open QuaternionForms QuaternionForms.Weil QuaternionForms.Weil.Numbers
open GeneralLinearForms.MainStatements₂
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open GeneralLinearForms.Unique (Cpt Der Hilbert)
open RamanujanSelberg (Pl q)
open LocalLanglandsTheory NumberField Filter Function
open Parameters Realization Spectrum
open scoped Classical Pointwise ComplexConjugate
variable {W : Candidate} {K : Type} [Field K] [NumberField K] {i : K →+* Qb}
    {L M : Langlands} {A B : Cpt} {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}

def kernel_equiv (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ) :
    Der (factor s) ≃ₜ* φ.toMonoidHom.ker := by
  let R := splitClock s
  have x := shape_over R u
  have y := (original_link L m).gal
  have b := original_below L m
  let f : Der (factor s) → φ.toMonoidHom.ker :=
    fun z => ⟨sec R z,derived_kernel R x h y z.2⟩
  let g : φ.toMonoidHom.ker → Der (factor s) :=
    fun z => ⟨(R.f z.val).2,kernel_derived R x y b z.2⟩
  have gf (z) : g (f z) = z := Subtype.ext (congrArg Prod.snd (sec_val R z.val))
  have fg (z) : f (g z) = z := Subtype.ext (R.f.injective
    ((sec_val R _).trans (Prod.ext (no_time R b z.2).symm rfl)))
  exact ContinuousMulEquiv.mk' (Homeomorph.mk ⟨f,g,gf,fg⟩
    (((sec R).continuous.comp continuous_subtype_val).subtype_mk _)
    ((R.f.continuous.comp continuous_subtype_val).snd.subtype_mk _))
    fun a b => Subtype.ext (map_mul (sec R) a.val b.val)

theorem auxiliary_product {I : Type} {T : I → Type}
    [∀ i, Group (T i)] [∀ i, TopologicalSpace (T i)]
    [∀ i, IsTopologicalGroup (T i)] [∀ i, T2Space (T i)]
    (r : FiniteLaws L ℚ) (u : Shape.Shape L) (h : W.IsWeil) (m : W.IsQuotient L φ)
    (e : φ.toMonoidHom.ker ≃ₜ* (∀ i, T i))
    (j : ∀ i, Lie.IsSimple (T i ⧸ Subgroup.center (T i))) : Auxiliary := by
  obtain ⟨s⟩ := u.split
  exact ⟨L,W,φ,s,h,m,r,u,CentralKernel.product ((kernel_equiv s u h m).trans e) j⟩

end WeilDescent.Native
end ReturnComparison.Gaussian
