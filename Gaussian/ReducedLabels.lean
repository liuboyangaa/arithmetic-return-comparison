import Gaussian.ProjectSides
import Gaussian.NativeFlat

noncomputable section
namespace ReturnComparison.Gaussian
namespace Reduction
open WeilDescent WeilDescent.Native
open GeneralLinearForms.Unique (CentralIsogenyKernel Adapted)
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
    {L M : Langlands} {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] {v : Pl K} {p : Nat.Primes} {n d m : ℕ}
    {P : Isobaric K} {x : L.Z} {σ : GQ}


open GeneralLinearForms.Unique (St_weil)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (TateLifts IsModel)
variable (s : Shape.Splitting L) (t : Shape.Splitting M)
    {φ : L.Z →ₜ* W.W} {ψ : M.Z →ₜ* W.W}


variable (f : Map (original L).datum A) (g : Map (original M).datum B)
  {w : f.datum.Z ≃ₜ* g.datum.Z}

def Silent (i : K →+* Qb) (P : Isobaric K) : Prop :=
  ∀ z : L.Z, f.π z = 1 → L.χ i P z = L.χ i P 1

def Agreement (w : f.datum.Z ≃ₜ* g.datum.Z) (i : K →+* Qb) (P : Isobaric K) : Prop :=
  ∀ x : L.Z, ∀ y : M.Z, w (f.π x) = g.π y → L.χ i P x = M.χ i P y

theorem forced (e : Agreement f g w i P) : Silent f i P ∧ Silent g i P := by
  have c : f.π (1 : L.Z) = 1 := map_one _
  have d : g.π (1 : M.Z) = 1 := map_one _
  have b := e 1 1 (by rw [c,d,map_one])
  exact ⟨fun x j => (e x 1 (by rw [j,d,map_one])).trans b.symm,
    fun y j => (e 1 y (by rw [j,c,map_one])).symm.trans b⟩

theorem on_right (p : IsOpenMap f.π) (q : IsOpenMap g.π)
    (o : IsOpenMap (original L).datum.gal) (b : CompleteTests (original L).datum)
    (l : ∀ x, g.datum.gal (w x) = f.datum.gal x) (c : RationalRead w)
    (a : Unramified K) (r : FiniteLaws L K) (d : FiniteLaws M K)
    (k : Silent g i P) : Agreement f g w i P := by
  obtain ⟨u,t⟩ := native_records r i P
  obtain ⟨v,j⟩ := native_records d i P
  have z (y) (h : g.field i y = 1) : v.val y = v.val 1 := by
    rw [j,j]
    exact k _ (congrArg Subtype.val h)
  intro x y m
  have sub : y ∈ M.sub i ↔ x ∈ L.sub i := by
    rw [mem_native,mem_native]
    refine (g.subgroup i y).symm.trans (Iff.trans ?_ (f.subgroup i x))
    rw [← m]
    exact lies_iff l i _
  by_cases h : x ∈ L.sub i
  · let X : fieldGroup (original L).datum i := ⟨x,mem_native.mp h⟩
    let Y : fieldGroup (original M).datum i := ⟨y,mem_native.mp (sub.mpr h)⟩
    exact (t X).symm.trans ((f.compare_one g p q o b l c
      (native_uniform a r d t j) z X Y m).trans (j Y))
  · rw [(r.bijection i).off P _ h,(d.bijection i).off P _ (mt sub.mp h)]

end Reduction
end ReturnComparison.Gaussian
