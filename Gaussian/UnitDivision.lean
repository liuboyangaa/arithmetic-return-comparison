import Gaussian.UnitKernel

noncomputable section
namespace ReturnComparison.Gaussian
namespace Rigid
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Preadditive Arithmetic
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C] {U V X Y Z : C}
variable [MonoidalCategory C]
open Grading

variable {M : Measures C} (h : System M)

include h in
theorem division : Division (𝟙_ C) := by
  refine ⟨fun e => zero_ne_one ((M.empty _ e).symm.trans h.one),?_⟩
  intro f p
  have := h.left (kernel.ι f)
  have := h.right (kernel.ι f)
  have q := M.empty _ (disjoint f)
  rw [h.mul,mul_eq_zero] at q
  rcases q with t|t
  · have z := h.bundle (image.ι f) t
    have l : image.ι f = 0 := ((IsZero.iff_id_eq_zero _).mpr z).eq_of_src _ _
    exact (p ((image.fac f).symm.trans (by rw [l,comp_zero]))).elim
  · have k := h.bundle (kernel.ι f) t
    have j : Mono f := Abelian.mono_of_kernel_ι_eq_zero f
      (((IsZero.iff_id_eq_zero _).mpr k).eq_of_src _ _)
    have : Epi f := by
      by_contra n
      exact strict_numbers M h.ranks h.degrees ⟨f,j,n⟩ ⟨rfl,rfl⟩
    exact isIso_of_mono_of_epi f

def scale : Scale C where
  r := M.rank
  add := h.ranks
  pos X := by
    by_cases j : 𝟙 X = 0
    · exact (M.empty X j).ge
    rcases M.positive X j with k|k
    · exact k.le
    · exact k.1.ge
  one := h.one
  mul := h.mul
  endos := division h

end Rigid
end ReturnComparison.Gaussian
