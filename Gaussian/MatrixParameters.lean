import Gaussian.RawWeil

/-! Equivalence between the matrix-valued functions in Datum.IsRep
(and their restrictions to the actual field subgroup) and continuous
finite dimensional unitary characters. Off-subgroup values play no role. -/
noncomputable section
namespace ReturnComparison.Gaussian
open NumberField Filter Matrix RamanujanSelberg LocalLanglandsTheory
open GaussianFoundations.Motives.Arithmetic (exists_smul_prime liesOver)
open scoped Pointwise Topology ComplexConjugate
open Spectrum
namespace Parameters

variable {D D' : Datum} {K : Type} [Field K] [NumberField K] {ε : K →+* Qb}
  {v : Pl K} {p : Nat.Primes} {x : D.Z} {σ : GQ} {i : ℤ} {c : SU2}
  {n m : ℕ}

def fieldGroup (D : Datum) (ε : K →+* Qb) : Subgroup D.Z where
  carrier := {x | D.H ε x}
  one_mem' a := by simp
  mul_mem' {x y} l r a := by rw [map_mul,AlgEquiv.mul_apply,r a,l a]
  inv_mem' {x} l a := by rw [map_inv]; exact (D.gal x).symm_apply_eq.mpr (l a).symm

def of_matrices {ρ : D.Z → Mat n} (h : D.IsRep ε ρ) : positive (fieldGroup D ε) :=
  ⟨fun z => (ρ z).trace,n,{ toFun := fun z => ρ z, map_one' := h.one, map_mul' := fun x y => h.mul x y x.property y.property },
    continuousOn_iff_continuous_domRestrict.mp h.cont,
    fun g => Matrix.mem_unitaryGroup_iff'.mpr (h.unitary g g.property),fun _ => rfl⟩

open Classical in
def extendMatrices (ρ : fieldGroup D ε →ₜ* U n) (z : D.Z) : Mat n :=
  if l : D.H ε z then (ρ ⟨z,l⟩).val else 1

omit [NumberField K] in
theorem on_field (ρ : fieldGroup D ε →ₜ* U n) (g : fieldGroup D ε) :
    extendMatrices ρ g = (ρ g).val := dite_eq_left g.property

omit [NumberField K] in
theorem is_rep (ρ : fieldGroup D ε →ₜ* U n) : D.IsRep ε (extendMatrices ρ) := by
  refine ⟨?_,?_,?_,continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  · exact (on_field ρ 1).trans (by simp)
  · intro x y k l
    let u : fieldGroup D ε := ⟨_,k⟩
    let v : fieldGroup D ε := ⟨_,l⟩
    change extendMatrices ρ (u*v : fieldGroup D ε) = extendMatrices ρ u * extendMatrices ρ v
    rw [on_field,on_field,on_field,map_mul,Submonoid.coe_mul]
  · intro x k
    rw [extendMatrices,dite_eq_left k]
    exact (ρ _).property.1
  · have eq : Set.domRestrict (fieldGroup D ε : Set D.Z) (extendMatrices ρ) =
        fun z => (ρ z).val := funext (on_field ρ)
    change Continuous (Set.domRestrict (fieldGroup D ε : Set D.Z) (extendMatrices ρ))
    rw [eq]
    exact continuous_subtype_val.comp ρ.continuous

omit [NumberField K] in
theorem matrix_form (χ : positive (fieldGroup D ε)) :
    ∃ n, ∃ ρ : D.Z → Mat n, ∃ r : D.IsRep ε ρ, of_matrices r = χ := by
  obtain ⟨n,ρ,rfl⟩ := exists_rep χ
  exact ⟨n,extendMatrices ρ,is_rep ρ,Subtype.ext (funext fun z =>
    congrArg Matrix.trace (on_field ρ z))⟩

end Parameters

end ReturnComparison.Gaussian
