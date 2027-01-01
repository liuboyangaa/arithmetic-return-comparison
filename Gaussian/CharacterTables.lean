import Gaussian.SpectralRecovery
import GaussianModel.RankTwo.Automorphic.Covers.Characters

/-! A canonical semiring embedding into degree-one prime trace germs.
This is the positive character semiring, before group reconstruction. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Integers
open LanglandsGroupTheory Filter Topology Set
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)

namespace Spectrum
variable {L : Lin} [World L] [Integers.Large L] {Θ : Theta L}
  {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  (Λ : Labels N E) {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
  {X : Type} [TopologicalSpace X] [T2Space X]

variable {n m : ℕ} {ρ : Λ.group →ₜ* U n} {σ : Λ.group →ₜ* U m}
  {a b : Place E → ℂ}

open Automorphic
variable {G : Type} [Group G] [TopologicalSpace G]

def positive (G : Type) [Group G] [TopologicalSpace G] : Subsemiring (G → ℂ) where
  carrier := {χ | ∃ n, IsChar n χ}
  zero_mem' := ⟨0,(isChar_const (G := G) 0).of_eq rfl (fun _ => by simp)⟩
  one_mem' := ⟨1,isChar_one⟩
  add_mem' := fun ⟨_,u⟩ ⟨_,v⟩ => ⟨_,u.add v⟩
  mul_mem' := fun ⟨_,u⟩ ⟨_,v⟩ => ⟨_,u.mul v⟩

def of_rep {n : ℕ} (ρ : G →ₜ* U n) : positive G :=
  ⟨tr ∘ ρ,n,(Submonoid.subtype _).comp ρ.toMonoidHom,
    continuous_subtype_val.comp ρ.continuous,fun g => (ρ g).property,fun _ => rfl⟩

theorem exists_rep (χ : positive G) : ∃ n, ∃ ρ : G →ₜ* U n, of_rep ρ = χ := by
  obtain ⟨n,ρ,c,u,t⟩ := χ.property
  exact ⟨n,⟨ρ.codRestrict _ u,c.subtype_mk _⟩,Subtype.ext (funext t)⟩

def cutOne (E : Type) [Field E] [NumberField E] : Filter (Place E) :=
  cofinite ⊓ 𝓟 {v | primeDegree v = 1}

abbrev Table (E : Type) [Field E] [NumberField E] := Germ (cutOne E) ℂ

theorem table_eq : (a : Table E) = b ↔
    ∀ᶠ v in cofinite, primeDegree v = 1 → a v = b v :=
  Germ.coe_eq.trans eventually_inf_principal

open Classical in
def testPoint (v : Place E) : Λ.group :=
  if h : ∃ u, Λ.IsFrob v u then h.choose else 1

theorem testPoint_spec : ∀ᶠ v in cofinite, Λ.IsFrob v (testPoint Λ v) := by
  filter_upwards [Λ.eventually_exists] with v h
  rw [testPoint,dite_eq_left h]
  exact h.choose_spec

def record : positive Λ.group →+* Table E where
  toFun χ := ↑(fun v => χ.val (testPoint Λ v))
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {Λ}

theorem record_iff : record Λ (of_rep ρ) = (a : Table E) ↔ Reads ρ a := by
  change ((fun v => tr (ρ (testPoint Λ v))) : Table E) = _ ↔ _
  rw [table_eq]
  constructor
  · intro h
    filter_upwards [h,testPoint_spec Λ] with v m w d using ⟨_,w,m d⟩
  · intro h
    filter_upwards [h.all,testPoint_spec Λ] with v m w d using m d _ w

theorem record_injective : Function.Injective (record Λ) := by
  intro χ ψ e
  obtain ⟨_,u,rfl⟩ := exists_rep χ
  obtain ⟨_,t,rfl⟩ := exists_rep ψ
  have k : Reads t (fun v => tr (t (testPoint Λ v))) := record_iff.mp rfl
  exact Subtype.ext (funext ((record_iff.mp e).unique k))

end Spectrum

end ReturnComparison.Gaussian
