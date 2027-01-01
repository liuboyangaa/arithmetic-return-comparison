import Gaussian.ExactRow

/-! A graph-height formula in the original Gaussian category. It
requires only a left inverse, with the two appropriate metric bounds. -/
noncomputable section
namespace ReturnComparison.Gaussian
open GaussianFoundations GaussianFoundations.Lin.Sub
open GaussianFoundations.Places GaussianFoundations.Motives
open ShtukaTheory ShtukaTheory.ModelOverPrimes
open Filter MeasureTheory Topology
open scoped ENNReal
namespace Scalars
variable {L : Lin} [World L] {A B : Zones L} {f g : L.Map Unit Unit} {U V : L.Div}

omit [World L] in
theorem diagonal_image (f : L.Map Unit Unit) :
    ((1 : L.Map Unit Unit).prod f).image ((⊤ : L.Sub Unit).map (.pair 1 1)) = f.graph := by
  apply rel_ext
  intro x y
  rw [Lin.Map.rel_graph]
  simp [Lin.Sub.Rel,Sum.elim_eq_iff]

theorem line_height (m : f.Mor (fun _ => U) 0) (n : g.Mor 0 (fun _ => U))
    (l : g * f = 1) :
    ht f.graph = -ddeg (0 ⊓ U) := by
  have o : (1 : L.Map Unit Unit).Mor (fun _ => 0) (fun _ => 0) :=
    .one fun _ => le_rfl
  let d := (Mat.pair 1 1 : Mat Unit (Unit ⊕ Unit))
  have b : Bdl ((⊤ : L.Sub Unit).map d) := Bdl.map Bdl.top
  have a := (o.prod m).deg_image (o.prod n) b (by
    intro x _
    have e (y) : g (f y) = y := by
      change (g*f) y = _
      rw [l]
      rfl
    simp [e]
    funext i; cases i <;> rfl)
  rw [diagonal_image,deg_diag _ _ Bdl.top] at a
  have c : Sum.elim (fun _ : Unit => (0 : L.Div)) (0 : Unit → L.Div) = 0 := by
    funext i; cases i <;> rfl
  rw [c,deg_top] at a
  apply neg_eq_iff_eq_neg.mp
  simpa [deg] using a

def Measures (f g : L.Map Unit Unit) (U : L.Div) : Prop :=
  g * f = 1 ∧ f * g = 1 ∧ f.Mor 0 (fun _ => U) ∧ g.Mor 0 (fun _ => -U)

theorem ratio_height {r s : L.Map Unit Unit} (m : Measures f g U) (n : Measures r s V) :
    ht (f * s).graph = ddeg ((U - V) ⊔ 0) := by
  obtain ⟨a,_,b,c⟩ := m
  obtain ⟨_,d,e,h⟩ := n
  have t : (f * s).Mor (fun _ => V-U) 0 := by
    have k : (f * s).Mor 0 (fun _ => U-V) := by
      have i := b.add_const (-V)
      have j : f.Mor (fun _ => -V) (fun _ => U-V) := by simpa [sub_eq_add_neg] using i
      exact j.mul h
    have u := k.add_const (V-U)
    simpa [show (fun _ : Unit => (0 : L.Div)) = 0 by rfl] using u
  have l : (r * g).Mor 0 (fun _ => V-U) := by
    have i : r.Mor (fun _ => -U) (fun _ => V-U) := by
      simpa [sub_eq_add_neg] using e.add_const (-U)
    exact i.mul c
  rw [line_height t l (by rw [mul_assoc,← mul_assoc g,a,one_mul,d]),← map_neg,neg_inf]
  simp [sup_comm]

end Scalars

end ReturnComparison.Gaussian
