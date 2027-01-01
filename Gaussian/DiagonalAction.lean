import Gaussian.PackedAction

/-! Integral action for every coordinate twist, including unequal ones.
Disjoint slots automatically preserve every relation in the old slots. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Lin.Map
open Function Set
namespace MatrixObstruction
variable {L : Lin} {S : Set Site} {ι : Type} [Finite ι]
    {Φ : L.Sub (Two ⊕ Unit)} {Q : L.Sub Unit}
    {x : Two → L.M} {y : Unit → L.M}

variable [World L] {a b : Op L} {X Y : L.Sub ι} {D : ι → L.Div}

def diagonal (ι : Type) [Finite ι] (a : Op L) : L.Map ι ι :=
  (ofMat (.pull (fun i => (i, ())))).comp ((a.right ι).comp (ofMat (.pull Prod.fst)))

omit [World L] in
@[simp]
theorem diagonal_apply (a : Op L) (v : ι → L.M) (i : ι) :
    diagonal ι a v i = a (fun _ => v i) () := by simp [diagonal]

theorem diagonal_integral (n : Neutral a.graph) (D : ι → L.Div) :
    (diagonal ι a).Mor D D := by
  have h (i : ι) : a.Mor (fun _ => D i) (fun _ => D i) := by
    simpa using (mor_zero_iff.mpr n).add_const (D i)
  have u := Mor.pi (f := fun _ : ι => a) (D := fun p => D p.1) (E := fun p => D p.1) h
  exact (Mor.ofMat (.pull (e := fun i => (i, ())) fun _ => le_rfl)).comp
    (u.comp (Mor.ofMat (.pull (e := Prod.fst) fun _ => le_rfl)))

theorem diagonal_preserves (h : Indep a.graph X) {v : ι → L.M} (m : v ∈ X) :
    diagonal ι a v ∈ X := by
  obtain ⟨y,k,e⟩ := mem_map.1 ((map_tens h .fst).le (show (fun p => v p.2) ∈ _
    from mem_tens.2 ⟨by simp,fun _ => m⟩))
  have r (i) : (fun u => y (.inl u, i)) = fun _ => v i :=
    funext fun u => by simpa using congrFun e (u,i)
  have w : diagonal ι a v = fun i => y (.inr (),i) := by
    ext i
    have f := mem_graph.mp ((mem_tens.mp k).1 i)
    rw [r] at f
    exact (diagonal_apply _ _ _).trans (congrFun f ())
  rw [w]
  exact (mem_tens.mp k).2 _

end MatrixObstruction

end ReturnComparison.Gaussian
