import Gaussian.CoherentUnit

noncomputable section
namespace ReturnComparison.Gaussian
namespace Profile
open GaussianFoundations GaussianFoundations.Converse GaussianFoundations.Lin.Sub
open CategoryTheory CategoryTheory.MonoidalCategory GaussianFoundations.Statement GaussianFoundations.Sheaf
variable {L : Lin} [World L] [Sheaves L]
open Shape (Map)
variable {s t u : Shape} {E F : Obj L} {T : Grade}

def sizeAt (T : Grade) (X : Fam L s) : ℝ := rnk.of (X.fib T)

def mass (T : Grade) (E : Obj L) : ℝ := sizeAt T E.top - sizeAt T E.bot

theorem monotone {X Y : Fam L s} (l : X ≤ Y) : sizeAt T X ≤ sizeAt T Y :=
  rk_mono (sat.mono (Fam.le_iff.mp l T))

theorem nonneg (T : Grade) (E : Obj L) : 0 ≤ mass T E :=
  sub_nonneg.mpr (monotone E.le)

theorem fiber_exact (T : Grade) (f : Map t s) (X : Fam L s) :
    sizeAt T (X ⊓ .comap f ⊥) + sizeAt T (X.map f) = sizeAt T X :=
  rnk.exact (Mat.pull (f.fib T)) (X.fib T)

theorem split (T : Grade) (R : Fam L u) (p : Map s u) (q : Map t u) (K : Fam L t)
    (i : ∀ z : Vec L u, pull p z = 0 → pull q z = 0 → z = 0)
    (h : ∀ y, y ∈ K ↔ ∃ z ∈ R, pull p z = 0 ∧ pull q z = y) :
    sizeAt T R = sizeAt T (R.map p) + sizeAt T K := by
  have k : R ⊓ .comap p ⊥ ⊓ .comap q ⊥ = ⊥ :=
    le_bot_iff.1 fun z => by simpa using fun _ => i z
  have l : (R ⊓ .comap p ⊥).map q = K :=
    SetLike.ext (by simp [h,Fam.mem_map,and_assoc])
  have a := fiber_exact T p R
  have b := fiber_exact T q (R ⊓ .comap p ⊥)
  rw [k,l,show sizeAt T (⊥ : Fam L u) = 0 from rnk.of_bot,zero_add] at b
  rw [← a,← b,add_comm]

theorem exact_arrow (T : Grade) (f : E ⟶ F) :
    sizeAt T (range f) + sizeAt T (ker f) = sizeAt T E.top + sizeAt T F.bot := by
  rw [← (spans f).onto,← map_graph,← split T _ .inl .inr _ eq_zero_of_pull,
    ← split T _ .inr .inl _ fun z a b => eq_zero_of_pull z b a]
  · exact fun x => mem_ker.trans ⟨fun h => ⟨join x 0, by simpa⟩,fun ⟨z,m,a,b⟩ => by simpa [a,b] using m⟩
  · exact fun y => (f.null (zero_mem _)).symm.trans
      ⟨fun h => ⟨join 0 y, by simpa⟩,fun ⟨z,m,a,b⟩ => by simpa [a,b] using m⟩

theorem invariant (T : Grade) (e : E ≅ F) : mass T E = mass T F := by
  have t := exact_arrow T e.hom
  rw [range_of_epi,ker_of_mono] at t
  unfold mass
  linarith

end Profile
end ReturnComparison.Gaussian
